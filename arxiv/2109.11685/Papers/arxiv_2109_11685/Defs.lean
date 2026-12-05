module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azka Muji Burohman, Bart Besselink,
   Jacquelien M. A. Scherpen, M. Kanat Camlibel, "From data to reduced-order models via
   generalized balanced truncation", arXiv:2109.11685, https://arxiv.org/abs/2109.11685.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Matrix.Block
public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.RobustControl.HInftyCertificate

/-!
# Shared Definitions for Data-Driven Generalized Balanced Truncation

This module defines the discrete-time linear input/state/output systems (`DiscreteLTI`),
Petrov-Galerkin projections, generalized controllability and observability Gramians, quadratic
matrix inequality (QMI) sets, Schur complements (`schurCompl₂₂`, `schurCompl₂₂_def`), dual and
projected QMI matrices (`qmiDualMatrix`, `qmiProjMatrix`), noisy data trajectories
(`DataTrajectory`, `NoiseModel`, `dataMatrix`), data informativity for generalized Lyapunov
balancing (`IsInformativeForGLB`), and the a priori / a posteriori error-bound linear matrix
inequalities (`aPrioriLMIMatrix`, `aPosterioriLMIMatrix`) of Burohman, Besselink, Scherpen,
and Camlibel (`arXiv:2109.11685`).
-/

public section

namespace Papers.arxiv_2109_11685

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

/-! ### Block Row/Column Stacking Helpers -/

/-- Vertically stack two matrices `A : Matrix m₁ n R` and `B : Matrix m₂ n R` into
`Matrix (m₁ ⊕ m₂) n R`. -/
def stackRows {m₁ m₂ n R : Type*} (A : Matrix m₁ n R) (B : Matrix m₂ n R) :
    Matrix (m₁ ⊕ m₂) n R :=
  Matrix.of (Sum.elim A B)

@[simp]
theorem stackRows_apply_inl {m₁ m₂ n R : Type*} (A : Matrix m₁ n R) (B : Matrix m₂ n R)
    (i : m₁) (j : n) : stackRows A B (Sum.inl i) j = A i j := by rfl

@[simp]
theorem stackRows_apply_inr {m₁ m₂ n R : Type*} (A : Matrix m₁ n R) (B : Matrix m₂ n R)
    (i : m₂) (j : n) : stackRows A B (Sum.inr i) j = B i j := by rfl

/-- Horizontally concatenate two matrices `A : Matrix m n₁ R` and `B : Matrix m n₂ R` into
`Matrix m (n₁ ⊕ n₂) R`. -/
def stackCols {m n₁ n₂ R : Type*} (A : Matrix m n₁ R) (B : Matrix m n₂ R) :
    Matrix m (n₁ ⊕ n₂) R :=
  Matrix.of fun i ↦ Sum.elim (A i) (B i)

@[simp]
theorem stackCols_apply_inl {m n₁ n₂ R : Type*} (A : Matrix m n₁ R) (B : Matrix m n₂ R)
    (i : m) (j : n₁) : stackCols A B i (Sum.inl j) = A i j := by rfl

@[simp]
theorem stackCols_apply_inr {m n₁ n₂ R : Type*} (A : Matrix m n₁ R) (B : Matrix m n₂ R)
    (i : m) (j : n₂) : stackCols A B i (Sum.inr j) = B i j := by rfl

@[simp]
theorem transpose_stackRows {m₁ m₂ n R : Type*} (A : Matrix m₁ n R) (B : Matrix m₂ n R) :
    (stackRows A B)ᵀ = stackCols Aᵀ Bᵀ := by
  ext i j
  cases j <;> rfl

@[simp]
theorem transpose_stackCols {m n₁ n₂ R : Type*} (A : Matrix m n₁ R) (B : Matrix m n₂ R) :
    (stackCols A B)ᵀ = stackRows Aᵀ Bᵀ := by
  ext i j
  cases i <;> rfl

/-! ### Discrete-Time Linear Systems and Transfer Functions -/

/-- A discrete-time linear input/state/output system `(A, B, C, D)` with state index `n`,
input index `m`, and output index `p` (Section 2.1, eq. (1)). -/
@[ext]
structure DiscreteLTI (n m p : Type*) where
  /-- State transition matrix `A ∈ ℝ^{n × n}`. -/
  A : Matrix n n ℝ
  /-- Input matrix `B ∈ ℝ^{n × m}`. -/
  B : Matrix n m ℝ
  /-- Output matrix `C ∈ ℝ^{p × n}`. -/
  C : Matrix p n ℝ
  /-- Feedthrough matrix `D ∈ ℝ^{p × m}`. -/
  D : Matrix p m ℝ

/-- The stacked system matrix `[[A, B], [C, D]] ∈ ℝ^{(n+p) × (n+m)}`. -/
def DiscreteLTI.systemMatrix {n m p : Type*} (sys : DiscreteLTI n m p) :
    Matrix (n ⊕ p) (n ⊕ m) ℝ :=
  Matrix.fromBlocks sys.A sys.B sys.C sys.D

theorem DiscreteLTI.systemMatrix_def {n m p : Type*} (sys : DiscreteLTI n m p) :
    sys.systemMatrix = Matrix.fromBlocks sys.A sys.B sys.C sys.D := by rfl

/-- Reconstruct a `DiscreteLTI` system from a stacked matrix `Z ∈ ℝ^{(n+p) × (n+m)}`. -/
def DiscreteLTI.ofSystemMatrix {n m p : Type*} (Z : Matrix (n ⊕ p) (n ⊕ m) ℝ) :
    DiscreteLTI n m p :=
  ⟨Z.toBlocks₁₁, Z.toBlocks₁₂, Z.toBlocks₂₁, Z.toBlocks₂₂⟩

@[simp]
theorem DiscreteLTI.ofSystemMatrix_A {n m p : Type*} (Z : Matrix (n ⊕ p) (n ⊕ m) ℝ) :
    (DiscreteLTI.ofSystemMatrix Z).A = Z.toBlocks₁₁ := by rfl

@[simp]
theorem DiscreteLTI.ofSystemMatrix_B {n m p : Type*} (Z : Matrix (n ⊕ p) (n ⊕ m) ℝ) :
    (DiscreteLTI.ofSystemMatrix Z).B = Z.toBlocks₁₂ := by rfl

@[simp]
theorem DiscreteLTI.ofSystemMatrix_C {n m p : Type*} (Z : Matrix (n ⊕ p) (n ⊕ m) ℝ) :
    (DiscreteLTI.ofSystemMatrix Z).C = Z.toBlocks₂₁ := by rfl

@[simp]
theorem DiscreteLTI.ofSystemMatrix_D {n m p : Type*} (Z : Matrix (n ⊕ p) (n ⊕ m) ℝ) :
    (DiscreteLTI.ofSystemMatrix Z).D = Z.toBlocks₂₂ := by rfl

@[simp]
theorem DiscreteLTI.systemMatrix_ofSystemMatrix {n m p : Type*}
    (Z : Matrix (n ⊕ p) (n ⊕ m) ℝ) :
    (DiscreteLTI.ofSystemMatrix Z).systemMatrix = Z := by
  rw [DiscreteLTI.systemMatrix_def, ofSystemMatrix_A, ofSystemMatrix_B, ofSystemMatrix_C,
    ofSystemMatrix_D, Matrix.fromBlocks_toBlocks]

@[simp]
theorem DiscreteLTI.ofSystemMatrix_systemMatrix {n m p : Type*}
    (sys : DiscreteLTI n m p) :
    DiscreteLTI.ofSystemMatrix sys.systemMatrix = sys := by
  ext <;> simp [DiscreteLTI.systemMatrix_def]

theorem DiscreteLTI.systemMatrix_injective {n m p : Type*} :
    Function.Injective (@DiscreteLTI.systemMatrix n m p) := by
  intro sys₁ sys₂ h
  have := congrArg DiscreteLTI.ofSystemMatrix h
  simpa using this

/-- The complex transfer function `G(z) = C (z I - A)⁻¹ B + D` evaluated at `z ∈ ℂ`
(Section 1, Notation). -/
noncomputable def DiscreteLTI.transferFn {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : DiscreteLTI n m p) (z : ℂ) : Matrix p m ℂ :=
  sys.C.map Complex.ofRealHom *
    (z • (1 : Matrix n n ℂ) - sys.A.map Complex.ofRealHom)⁻¹ *
    sys.B.map Complex.ofRealHom +
  sys.D.map Complex.ofRealHom

theorem DiscreteLTI.transferFn_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : DiscreteLTI n m p) (z : ℂ) :
    sys.transferFn z =
      sys.C.map Complex.ofRealHom *
        (z • (1 : Matrix n n ℂ) - sys.A.map Complex.ofRealHom)⁻¹ *
        sys.B.map Complex.ofRealHom +
      sys.D.map Complex.ofRealHom := by rfl

/-- The discrete-time `ℋ_∞`-norm `‖Σ‖_{ℋ_∞} = sup_{ω ∈ ℝ} ‖G(e^{iω})‖₂`
(Section 1, Notation), using the Euclidean operator norm on `Matrix p m ℂ`. -/
noncomputable def DiscreteLTI.hInftyNorm {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    (sys : DiscreteLTI n m p) : ℝ :=
  RobustControl.hInftyNorm (fun ω : ℝ ↦ sys.transferFn (Complex.exp (Complex.I * (ω : ℂ))))

theorem DiscreteLTI.hInftyNorm_def {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    (sys : DiscreteLTI n m p) :
    sys.hInftyNorm =
      RobustControl.hInftyNorm
        (fun ω : ℝ ↦ sys.transferFn (Complex.exp (Complex.I * (ω : ℂ)))) := by rfl

/-- The `ℋ_∞`-norm of the difference `Σ₁ - Σ₂`, defined directly on the difference of transfer
functions `sup_{ω ∈ ℝ} ‖G₁(e^{iω}) - G₂(e^{iω})‖₂`. -/
noncomputable def DiscreteLTI.hInftyDist {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] [DecidableEq m] [Fintype p]
    (sys₁ : DiscreteLTI n m p) (sys₂ : DiscreteLTI r m p) : ℝ :=
  RobustControl.hInftyNorm
    (fun ω : ℝ ↦
      sys₁.transferFn (Complex.exp (Complex.I * (ω : ℂ))) -
      sys₂.transferFn (Complex.exp (Complex.I * (ω : ℂ))))

theorem DiscreteLTI.hInftyDist_def {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] [DecidableEq m] [Fintype p]
    (sys₁ : DiscreteLTI n m p) (sys₂ : DiscreteLTI r m p) :
    sys₁.hInftyDist sys₂ =
      RobustControl.hInftyNorm
        (fun ω : ℝ ↦
          sys₁.transferFn (Complex.exp (Complex.I * (ω : ℂ))) -
          sys₂.transferFn (Complex.exp (Complex.I * (ω : ℂ)))) := by rfl

theorem DiscreteLTI.hInftyDist_comm {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] [DecidableEq m] [Fintype p]
    (sys₁ : DiscreteLTI n m p) (sys₂ : DiscreteLTI r m p) :
    sys₁.hInftyDist sys₂ = sys₂.hInftyDist sys₁ := by
  simp only [hInftyDist_def, RobustControl.hInftyNorm_def]
  congr 1
  ext y
  simp only [Set.mem_range]
  constructor <;> rintro ⟨ω, rfl⟩ <;> exact ⟨ω, norm_sub_rev _ _⟩

/-- Reduced-order model obtained via Petrov-Galerkin projection with matrices `V, W ∈ ℝ^{n × r}`
(Section 2.1, eq. (2)): `(Wᵀ A V, Wᵀ B, C V, D)`. -/
def DiscreteLTI.petrovGalerkin {n r m p : Type*} [Fintype n]
    (sys : DiscreteLTI n m p) (V W : Matrix n r ℝ) : DiscreteLTI r m p :=
  ⟨Wᵀ * sys.A * V, Wᵀ * sys.B, sys.C * V, sys.D⟩

@[simp]
theorem DiscreteLTI.petrovGalerkin_A {n r m p : Type*} [Fintype n]
    (sys : DiscreteLTI n m p) (V W : Matrix n r ℝ) :
    (sys.petrovGalerkin V W).A = Wᵀ * sys.A * V := by rfl

@[simp]
theorem DiscreteLTI.petrovGalerkin_B {n r m p : Type*} [Fintype n]
    (sys : DiscreteLTI n m p) (V W : Matrix n r ℝ) :
    (sys.petrovGalerkin V W).B = Wᵀ * sys.B := by rfl

@[simp]
theorem DiscreteLTI.petrovGalerkin_C {n r m p : Type*} [Fintype n]
    (sys : DiscreteLTI n m p) (V W : Matrix n r ℝ) :
    (sys.petrovGalerkin V W).C = sys.C * V := by rfl

@[simp]
theorem DiscreteLTI.petrovGalerkin_D {n r m p : Type*} [Fintype n]
    (sys : DiscreteLTI n m p) (V W : Matrix n r ℝ) :
    (sys.petrovGalerkin V W).D = sys.D := by rfl

/-- Similarity transformation of a state-space system `(T A T⁻¹, T B, C T⁻¹, D)`
(Section 2.2, eq. (4)). -/
noncomputable def DiscreteLTI.similarityTransform {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : DiscreteLTI n m p) (T : Matrix n n ℝ) : DiscreteLTI n m p :=
  ⟨T * sys.A * T⁻¹, T * sys.B, sys.C * T⁻¹, sys.D⟩

@[simp]
theorem DiscreteLTI.similarityTransform_A {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : DiscreteLTI n m p) (T : Matrix n n ℝ) :
    (sys.similarityTransform T).A = T * sys.A * T⁻¹ := by rfl

@[simp]
theorem DiscreteLTI.similarityTransform_B {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : DiscreteLTI n m p) (T : Matrix n n ℝ) :
    (sys.similarityTransform T).B = T * sys.B := by rfl

@[simp]
theorem DiscreteLTI.similarityTransform_C {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : DiscreteLTI n m p) (T : Matrix n n ℝ) :
    (sys.similarityTransform T).C = sys.C * T⁻¹ := by rfl

@[simp]
theorem DiscreteLTI.similarityTransform_D {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : DiscreteLTI n m p) (T : Matrix n n ℝ) :
    (sys.similarityTransform T).D = sys.D := by rfl

/-- State-space realization of the difference system `Σ₁ - Σ₂` (Appendix E/F):
`A_d = blkdiag(A₁, A₂)`, `B_d = [B₁; B₂]`, `C_d = [C₁, -C₂]`, `D_d = D₁ - D₂`. -/
def DiscreteLTI.diff {n r m p : Type*}
    (sys₁ : DiscreteLTI n m p) (sys₂ : DiscreteLTI r m p) : DiscreteLTI (n ⊕ r) m p :=
  ⟨Matrix.fromBlocks sys₁.A 0 0 sys₂.A,
   stackRows sys₁.B sys₂.B,
   stackCols sys₁.C (-sys₂.C),
   sys₁.D - sys₂.D⟩

@[simp]
theorem DiscreteLTI.diff_A {n r m p : Type*}
    (sys₁ : DiscreteLTI n m p) (sys₂ : DiscreteLTI r m p) :
    (sys₁.diff sys₂).A = Matrix.fromBlocks sys₁.A 0 0 sys₂.A := by rfl

@[simp]
theorem DiscreteLTI.diff_B {n r m p : Type*}
    (sys₁ : DiscreteLTI n m p) (sys₂ : DiscreteLTI r m p) :
    (sys₁.diff sys₂).B = stackRows sys₁.B sys₂.B := by rfl

@[simp]
theorem DiscreteLTI.diff_C {n r m p : Type*}
    (sys₁ : DiscreteLTI n m p) (sys₂ : DiscreteLTI r m p) :
    (sys₁.diff sys₂).C = stackCols sys₁.C (-sys₂.C) := by rfl

@[simp]
theorem DiscreteLTI.diff_D {n r m p : Type*}
    (sys₁ : DiscreteLTI n m p) (sys₂ : DiscreteLTI r m p) :
    (sys₁.diff sys₂).D = sys₁.D - sys₂.D := by rfl

/-! ### Generalized Gramians and Balancing -/

/-- `P = Pᵀ > 0` is a generalized controllability Gramian of `sys` if `A P Aᵀ - P + B Bᵀ < 0`,
i.e., `P - A P Aᵀ - B Bᵀ > 0` (Section 2.2). -/
def DiscreteLTI.IsGenCtrbGramian {n m p : Type*} [Fintype n] [Fintype m]
    (sys : DiscreteLTI n m p) (P : Matrix n n ℝ) : Prop :=
  P.PosDef ∧ (P - sys.A * P * sys.Aᵀ - sys.B * sys.Bᵀ).PosDef

theorem DiscreteLTI.isGenCtrbGramian_iff {n m p : Type*} [Fintype n] [Fintype m]
    (sys : DiscreteLTI n m p) (P : Matrix n n ℝ) :
    sys.IsGenCtrbGramian P ↔ P.PosDef ∧ (P - sys.A * P * sys.Aᵀ - sys.B * sys.Bᵀ).PosDef := by
  rfl

/-- `Q = Qᵀ > 0` is a generalized observability Gramian of `sys` if `Aᵀ Q A - Q + Cᵀ C < 0`,
i.e., `Q - Aᵀ Q A - Cᵀ C > 0` (Section 2.2). -/
def DiscreteLTI.IsGenObsvGramian {n m p : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTI n m p) (Q : Matrix n n ℝ) : Prop :=
  Q.PosDef ∧ (Q - sys.Aᵀ * Q * sys.A - sys.Cᵀ * sys.C).PosDef

theorem DiscreteLTI.isGenObsvGramian_iff {n m p : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTI n m p) (Q : Matrix n n ℝ) :
    sys.IsGenObsvGramian Q ↔ Q.PosDef ∧ (Q - sys.Aᵀ * Q * sys.A - sys.Cᵀ * sys.C).PosDef := by
  rfl

/-- `sys` is balanced in the sense of generalized Lyapunov balancing with diagonal generalized
Hankel singular values `σ : n → ℝ` (Section 2.2). -/
def DiscreteLTI.IsBalancedGLB {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] (sys : DiscreteLTI n m p) (σ : n → ℝ) : Prop :=
  (∀ i, 0 < σ i) ∧
    sys.IsGenCtrbGramian (Matrix.diagonal σ) ∧
    sys.IsGenObsvGramian (Matrix.diagonal σ)

theorem DiscreteLTI.isBalancedGLB_iff {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] (sys : DiscreteLTI n m p) (σ : n → ℝ) :
    sys.IsBalancedGLB σ ↔
      (∀ i, 0 < σ i) ∧
        sys.IsGenCtrbGramian (Matrix.diagonal σ) ∧
        sys.IsGenObsvGramian (Matrix.diagonal σ) := by rfl

/-- A nonsingular matrix `T` balances generalized Gramians `P, Q` into `diagonal σ` if
`T P Tᵀ = T⁻ᵀ Q T⁻¹ = diagonal σ` with `σ > 0` (Section 2.2, eq. (3)-(4)). -/
def IsBalancingTransform {n : Type*} [Fintype n] [DecidableEq n]
    (P Q T : Matrix n n ℝ) (σ : n → ℝ) : Prop :=
  IsUnit T.det ∧ (∀ i, 0 < σ i) ∧
    T * P * Tᵀ = Matrix.diagonal σ ∧
    T⁻¹ᵀ * Q * T⁻¹ = Matrix.diagonal σ

theorem isBalancingTransform_iff {n : Type*} [Fintype n] [DecidableEq n]
    (P Q T : Matrix n n ℝ) (σ : n → ℝ) :
    IsBalancingTransform P Q T σ ↔
      IsUnit T.det ∧ (∀ i, 0 < σ i) ∧
        T * P * Tᵀ = Matrix.diagonal σ ∧
        T⁻¹ᵀ * Q * T⁻¹ = Matrix.diagonal σ := by rfl

/-- Standard truncation inclusion matrix `Π = [I_r; 0] ∈ ℝ^{n × r}` for `r ≤ n`
(Section 2.2). -/
def truncProjMatrix (n r : ℕ) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

@[simp]
theorem truncProjMatrix_apply (n r : ℕ) (i : Fin n) (j : Fin r) :
    truncProjMatrix n r i j = if i.1 = j.1 then 1 else 0 := by rfl

theorem truncProjMatrix_transpose_mul_self (n r : ℕ) (h : r ≤ n) :
    (truncProjMatrix n r)ᵀ * truncProjMatrix n r = (1 : Matrix (Fin r) (Fin r) ℝ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩]
  · simp [Matrix.transpose_apply, truncProjMatrix_apply, Fin.ext_iff]
  · intro k _ hk
    have hki : k.1 ≠ i.1 := fun h1 ↦ hk (Fin.ext h1)
    simp [Matrix.transpose_apply, truncProjMatrix_apply, hki]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-! ### Quadratic Matrix Inequalities (QMIs) -/

/-- Stacked matrix `[I_p; Zᵀ] ∈ ℝ^{(p+q) × p}` appearing in QMI evaluations. -/
def liftCol {p q : Type*} [DecidableEq p] (Z : Matrix p q ℝ) : Matrix (p ⊕ q) p ℝ :=
  stackRows (1 : Matrix p p ℝ) Zᵀ

theorem liftCol_def {p q : Type*} [DecidableEq p] (Z : Matrix p q ℝ) :
    liftCol Z = stackRows (1 : Matrix p p ℝ) Zᵀ := by rfl

/-- Evaluate the QMI form `[I_p; Zᵀ]ᵀ Ψ [I_p; Zᵀ]`. -/
def qmiEval {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ) (Z : Matrix p q ℝ) : Matrix p p ℝ :=
  (liftCol Z)ᵀ * Ψ * liftCol Z

theorem qmiEval_def {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ) (Z : Matrix p q ℝ) :
    qmiEval Ψ Z = (liftCol Z)ᵀ * Ψ * liftCol Z := by rfl

theorem qmiEval_eq_blocks {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ) (Z : Matrix p q ℝ) :
    qmiEval Ψ Z =
      Ψ.toBlocks₁₁ + Z * Ψ.toBlocks₂₁ + Ψ.toBlocks₁₂ * Zᵀ + Z * Ψ.toBlocks₂₂ * Zᵀ := by
  rw [qmiEval_def, liftCol_def]
  have hΨ : Ψ = Matrix.fromBlocks Ψ.toBlocks₁₁ Ψ.toBlocks₁₂ Ψ.toBlocks₂₁ Ψ.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks Ψ).symm
  conv_lhs => rw [hΨ]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, stackRows_apply_inl, stackRows_apply_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Fintype.sum_sum_type, Matrix.one_apply, Matrix.add_apply,
    add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The QMI solution set `ℳ = {Z ∈ ℝ^{p × q} : [I; Zᵀ]ᵀ Ψ [I; Zᵀ] ≥ 0}`
(Appendix B, eq. (26)). -/
def qmiSet {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ) : Set (Matrix p q ℝ) :=
  {Z | (qmiEval Ψ Z).PosSemidef}

theorem mem_qmiSet_iff {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} {Z : Matrix p q ℝ} :
    Z ∈ qmiSet Ψ ↔ (qmiEval Ψ Z).PosSemidef := by rfl

/-- Schur complement `Ψ | Ψ₂₂ := Ψ₁₁ - Ψ₁₂ Ψ₂₂⁻¹ Ψ₁₂ᵀ` (Section 1, Notation; Appendix B). -/
noncomputable def schurCompl₂₂ {p q : Type*} [Fintype q] [DecidableEq q]
    (Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ) : Matrix p p ℝ :=
  Ψ.toBlocks₁₁ - Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹ * Ψ.toBlocks₁₂ᵀ

theorem schurCompl₂₂_def {p q : Type*} [Fintype q] [DecidableEq q]
    (Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ) :
    schurCompl₂₂ Ψ = Ψ.toBlocks₁₁ - Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹ * Ψ.toBlocks₁₂ᵀ := by rfl

/-- Dual QMI matrix `Ψ^♯ := [[0, -I_q], [I_p, 0]] Ψ⁻¹ [[0, -I_p], [I_q, 0]]`
(Appendix B, eq. (27)). -/
noncomputable def qmiDualMatrix {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q]
    (Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ) : Matrix (q ⊕ p) (q ⊕ p) ℝ :=
  Matrix.fromBlocks (0 : Matrix q p ℝ) (-1 : Matrix q q ℝ) (1 : Matrix p p ℝ) 0 *
    Ψ⁻¹ *
    Matrix.fromBlocks (0 : Matrix p q ℝ) (-1 : Matrix p p ℝ) (1 : Matrix q q ℝ) 0

theorem qmiDualMatrix_def {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q]
    (Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ) :
    qmiDualMatrix Ψ =
      Matrix.fromBlocks (0 : Matrix q p ℝ) (-1 : Matrix q q ℝ) (1 : Matrix p p ℝ) 0 *
        Ψ⁻¹ *
        Matrix.fromBlocks (0 : Matrix p q ℝ) (-1 : Matrix p p ℝ) (1 : Matrix q q ℝ) 0 := by rfl

/-- Dual QMI set `ℳ₁ = {Z : [I; Z]ᵀ Ψ^♯ [I; Z] ≥ 0}` (Lemma A.1). -/
noncomputable def qmiDualSet {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q]
    (Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ) : Set (Matrix p q ℝ) :=
  {Z | (qmiEval (qmiDualMatrix Ψ) Zᵀ).PosSemidef}

theorem mem_qmiDualSet_iff {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q]
    {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} {Z : Matrix p q ℝ} :
    Z ∈ qmiDualSet Ψ ↔ (qmiEval (qmiDualMatrix Ψ) Zᵀ).PosSemidef := by rfl

/-- Reduced QMI matrix `Ψ_{V,W}` from eq. (13) / eq. (28) for two-sided projection `Wᵀ Z V`. -/
noncomputable def qmiProjMatrix {p q p' q' : Type*}
    [Fintype p] [Fintype q] [DecidableEq q] [Fintype q'] [DecidableEq q']
    (Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ) (V : Matrix q q' ℝ) (W : Matrix p p' ℝ) :
    Matrix (p' ⊕ q') (p' ⊕ q') ℝ :=
  let M := (Vᵀ * Ψ.toBlocks₂₂⁻¹ * V)⁻¹
  let A := Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹ * V
  Matrix.fromBlocks
    (Wᵀ * (schurCompl₂₂ Ψ + A * M * Aᵀ) * W)
    (Wᵀ * A * M)
    (M * Aᵀ * W)
    M

theorem qmiProjMatrix_def {p q p' q' : Type*}
    [Fintype p] [Fintype q] [DecidableEq q] [Fintype q'] [DecidableEq q']
    (Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ) (V : Matrix q q' ℝ) (W : Matrix p p' ℝ) :
    qmiProjMatrix Ψ V W =
      let M := (Vᵀ * Ψ.toBlocks₂₂⁻¹ * V)⁻¹
      let A := Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹ * V
      Matrix.fromBlocks
        (Wᵀ * (schurCompl₂₂ Ψ + A * M * Aᵀ) * W)
        (Wᵀ * A * M)
        (M * Aᵀ * W)
        M := by rfl

/-- Right-projected QMI matrix `Ψ_V` from eq. (29) (special case `W = I_p`). -/
noncomputable def qmiRightProjMatrix {p q q' : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype q'] [DecidableEq q']
    (Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ) (V : Matrix q q' ℝ) : Matrix (p ⊕ q') (p ⊕ q') ℝ :=
  qmiProjMatrix Ψ V (1 : Matrix p p ℝ)

theorem qmiRightProjMatrix_def {p q q' : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype q'] [DecidableEq q']
    (Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ) (V : Matrix q q' ℝ) :
    qmiRightProjMatrix Ψ V = qmiProjMatrix Ψ V (1 : Matrix p p ℝ) := by rfl

/-! ### Measurement Data, Noise Models, and Explaining Systems -/

/-- Finite input/state/output measurements `(u(0),...,u(L-1); x(0),...,x(L); y(0),...,y(L-1))`
harvested from the unknown discrete-time system (Section 3, eq. (6)-(7)). -/
structure DataTrajectory (n m p : Type*) (L : ℕ) where
  /-- State trajectory `x(0), x(1), ..., x(L) ∈ ℝ^n`. -/
  x : Fin (L + 1) → n → ℝ
  /-- Input sequence `u(0), ..., u(L-1) ∈ ℝ^m`. -/
  u : Fin L → m → ℝ
  /-- Output sequence `y(0), ..., y(L-1) ∈ ℝ^p`. -/
  y : Fin L → p → ℝ

/-- Data matrix `X_- = [x(0) ... x(L-1)] ∈ ℝ^{n × L}`. -/
def DataTrajectory.Xminus {n m p : Type*} {L : ℕ} (d : DataTrajectory n m p L) :
    Matrix n (Fin L) ℝ :=
  Matrix.of fun i k ↦ d.x k.castSucc i

/-- Data matrix `X_+ = [x(1) ... x(L)] ∈ ℝ^{n × L}`. -/
def DataTrajectory.Xplus {n m p : Type*} {L : ℕ} (d : DataTrajectory n m p L) :
    Matrix n (Fin L) ℝ :=
  Matrix.of fun i k ↦ d.x k.succ i

/-- Data matrix `U_- = [u(0) ... u(L-1)] ∈ ℝ^{m × L}`. -/
def DataTrajectory.Uminus {n m p : Type*} {L : ℕ} (d : DataTrajectory n m p L) :
    Matrix m (Fin L) ℝ :=
  Matrix.of fun i k ↦ d.u k i

/-- Data matrix `Y_- = [y(0) ... y(L-1)] ∈ ℝ^{p × L}`. -/
def DataTrajectory.Yminus {n m p : Type*} {L : ℕ} (d : DataTrajectory n m p L) :
    Matrix p (Fin L) ℝ :=
  Matrix.of fun i k ↦ d.y k i

/-- Stacked regressor data matrix `[X_-; U_-] ∈ ℝ^{(n+m) × L}`. -/
def DataTrajectory.XUminus {n m p : Type*} {L : ℕ} (d : DataTrajectory n m p L) :
    Matrix (n ⊕ m) (Fin L) ℝ :=
  stackRows d.Xminus d.Uminus

/-- Stacked response data matrix `[X_+; Y_-] ∈ ℝ^{(n+p) × L}`. -/
def DataTrajectory.XYplus {n m p : Type*} {L : ℕ} (d : DataTrajectory n m p L) :
    Matrix (n ⊕ p) (Fin L) ℝ :=
  stackRows d.Xplus d.Yminus

@[simp]
theorem DataTrajectory.Xminus_apply {n m p : Type*} {L : ℕ} (d : DataTrajectory n m p L)
    (i : n) (k : Fin L) : d.Xminus i k = d.x k.castSucc i := by rfl

@[simp]
theorem DataTrajectory.Xplus_apply {n m p : Type*} {L : ℕ} (d : DataTrajectory n m p L)
    (i : n) (k : Fin L) : d.Xplus i k = d.x k.succ i := by rfl

@[simp]
theorem DataTrajectory.Uminus_apply {n m p : Type*} {L : ℕ} (d : DataTrajectory n m p L)
    (i : m) (k : Fin L) : d.Uminus i k = d.u k i := by rfl

@[simp]
theorem DataTrajectory.Yminus_apply {n m p : Type*} {L : ℕ} (d : DataTrajectory n m p L)
    (i : p) (k : Fin L) : d.Yminus i k = d.y k i := by rfl

theorem DataTrajectory.XUminus_def {n m p : Type*} {L : ℕ} (d : DataTrajectory n m p L) :
    d.XUminus = stackRows d.Xminus d.Uminus := by rfl

theorem DataTrajectory.XYplus_def {n m p : Type*} {L : ℕ} (d : DataTrajectory n m p L) :
    d.XYplus = stackRows d.Xplus d.Yminus := by rfl

/-- A quadratic matrix inequality noise model `𝒩` parameterized by a symmetric matrix
`Φ = [[Φ₁₁, Φ₁₂], [Φ₁₂ᵀ, Φ₂₂]]` (Section 3, eq. (9)). -/
structure NoiseModel (n p : Type*) (L : ℕ) where
  /-- Symmetric block matrix `Φ ∈ ℝ^{(n+p+L) × (n+p+L)}`. -/
  Φ : Matrix ((n ⊕ p) ⊕ Fin L) ((n ⊕ p) ⊕ Fin L) ℝ
  /-- Symmetry of `Φ`. -/
  isSymm : Φ.IsSymm

/-- The noise set `𝒩 = {Z ∈ ℝ^{(n+p) × L} : [I; Zᵀ]ᵀ Φ [I; Zᵀ] ≥ 0}` (eq. (9)). -/
def NoiseModel.noiseSet {n p : Type*} {L : ℕ} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (nm : NoiseModel n p L) :
    Set (Matrix (n ⊕ p) (Fin L) ℝ) :=
  qmiSet nm.Φ

theorem NoiseModel.mem_noiseSet_iff {n p : Type*} {L : ℕ} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (nm : NoiseModel n p L) (Z : Matrix (n ⊕ p) (Fin L) ℝ) :
    Z ∈ nm.noiseSet ↔ (qmiEval nm.Φ Z).PosSemidef := by rfl

/-- Blanket Assumption 1: `𝒩` is bounded and has nonempty interior (Section 3). -/
def NoiseModel.SatisfiesAssumption1 {n p : Type*} {L : ℕ} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (nm : NoiseModel n p L) : Prop :=
  Bornology.IsBounded nm.noiseSet ∧ (interior nm.noiseSet).Nonempty

theorem NoiseModel.satisfiesAssumption1_iff_def {n p : Type*} {L : ℕ} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (nm : NoiseModel n p L) :
    nm.SatisfiesAssumption1 ↔
      Bornology.IsBounded nm.noiseSet ∧ (interior nm.noiseSet).Nonempty := by rfl

/-- The data transformation matrix `[[I, X_+; Y_-], [0, -X_-; -U_-]]` in eq. (11). -/
def dataLiftMatrix {n m p : Type*} {L : ℕ} [DecidableEq n] [DecidableEq p]
    (d : DataTrajectory n m p L) :
    Matrix ((n ⊕ p) ⊕ (n ⊕ m)) ((n ⊕ p) ⊕ Fin L) ℝ :=
  Matrix.fromBlocks (1 : Matrix (n ⊕ p) (n ⊕ p) ℝ) d.XYplus 0 (-d.XUminus)

theorem dataLiftMatrix_def {n m p : Type*} {L : ℕ} [DecidableEq n] [DecidableEq p]
    (d : DataTrajectory n m p L) :
    dataLiftMatrix d =
      Matrix.fromBlocks (1 : Matrix (n ⊕ p) (n ⊕ p) ℝ) d.XYplus 0 (-d.XUminus) := by rfl

/-- The data QMI matrix `N` from Section 3, eq. (11). -/
def dataMatrix {n m p : Type*} {L : ℕ} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L) :
    Matrix ((n ⊕ p) ⊕ (n ⊕ m)) ((n ⊕ p) ⊕ (n ⊕ m)) ℝ :=
  dataLiftMatrix d * nm.Φ * (dataLiftMatrix d)ᵀ

theorem dataMatrix_def {n m p : Type*} {L : ℕ} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L) :
    dataMatrix d nm = dataLiftMatrix d * nm.Φ * (dataLiftMatrix d)ᵀ := by rfl

theorem dataMatrix_isSymm {n m p : Type*} {L : ℕ} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L) :
    (dataMatrix d nm).IsSymm := by
  rw [dataMatrix_def]
  change (dataLiftMatrix d * nm.Φ * (dataLiftMatrix d)ᵀ)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, nm.isSymm.eq,
    Matrix.mul_assoc]

/-- The set `Σ` of all discrete-time systems explaining the data `(U_-, X, Y_-)` under noise
model `𝒩` (Section 3). -/
def explainingSystems {n m p : Type*} {L : ℕ} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L) : Set (DiscreteLTI n m p) :=
  {sys | d.XYplus - sys.systemMatrix * d.XUminus ∈ nm.noiseSet}

theorem mem_explainingSystems_iff {n m p : Type*} {L : ℕ} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L) (sys : DiscreteLTI n m p) :
    sys ∈ explainingSystems d nm ↔ d.XYplus - sys.systemMatrix * d.XUminus ∈ nm.noiseSet := by rfl

/-- Equivalence between `sys ∈ explainingSystems d nm` and the data QMI (10):
`[I; Zᵀ]ᵀ N [I; Zᵀ] ≥ 0` where `Z = sys.systemMatrix`. -/
theorem mem_explainingSystems_iff_qmi {n m p : Type*} {L : ℕ} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L) (sys : DiscreteLTI n m p) :
    sys ∈ explainingSystems d nm ↔ sys.systemMatrix ∈ qmiSet (dataMatrix d nm) := by
  rw [mem_explainingSystems_iff, NoiseModel.mem_noiseSet_iff, mem_qmiSet_iff]
  suffices h : qmiEval nm.Φ (d.XYplus - sys.systemMatrix * d.XUminus) =
      qmiEval (dataMatrix d nm) sys.systemMatrix by
    rw [h]
  have hmul : (dataLiftMatrix d)ᵀ * liftCol sys.systemMatrix =
      liftCol (d.XYplus - sys.systemMatrix * d.XUminus) := by
    rw [dataLiftMatrix_def, liftCol_def, liftCol_def]
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    cases i with
    | inl a =>
      simp only [Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        stackRows_apply_inl, stackRows_apply_inr, Matrix.one_apply, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, add_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp [eq_comm]
    | inr k =>
      simp only [Matrix.transpose_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        stackRows_apply_inl, stackRows_apply_inr, Matrix.one_apply,
        Matrix.neg_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
      rw [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply]
      congr 1
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [qmiEval_def, qmiEval_def, dataMatrix_def, ← hmul]
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- The generalized Slater condition (12) on `N`: there exists `S̄` such that
`[I; S̄]ᵀ N [I; S̄] > 0`. -/
def HasGeneralizedSlater {n m p : Type*} {L : ℕ} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L) : Prop :=
  ∃ Sbar : Matrix (n ⊕ p) (n ⊕ m) ℝ, (qmiEval (dataMatrix d nm) Sbar).PosDef

theorem hasGeneralizedSlater_iff {n m p : Type*} {L : ℕ} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L) :
    HasGeneralizedSlater d nm ↔
      ∃ Sbar : Matrix (n ⊕ p) (n ⊕ m) ℝ, (qmiEval (dataMatrix d nm) Sbar).PosDef := by rfl

/-- Full row rank of a matrix `M : Matrix a b ℝ`, equivalently surjectivity of `M.mulVec`,
or injectivity of `Mᵀ.mulVec`. -/
def HasFullRowRank {a b : Type*} [Fintype b] (M : Matrix a b ℝ) : Prop :=
  Function.Surjective M.mulVec

theorem hasFullRowRank_iff {a b : Type*} [Fintype b] (M : Matrix a b ℝ) :
    HasFullRowRank M ↔ Function.Surjective M.mulVec := by rfl

theorem hasFullRowRank_iff_transpose_injective {a b : Type*} [Fintype a] [Fintype b]
    (M : Matrix a b ℝ) :
    HasFullRowRank M ↔ Function.Injective Mᵀ.mulVec := by
  constructor
  · intro hsurj
    change Function.Injective Mᵀ.mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv' : Mᵀ *ᵥ v = 0 := hv
    have hdot : ∀ u : a → ℝ, u ⬝ᵥ v = 0 := by
      intro u
      rcases hsurj u with ⟨w, rfl⟩
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hv',
        zero_dotProduct]
    exact dotProduct_self_eq_zero.mp (hdot v)
  · intro hinj
    have hrank : LinearMap.ker Mᵀ.mulVecLin = ⊥ :=
      LinearMap.ker_eq_bot.mpr hinj
    have hfin : Module.finrank ℝ (LinearMap.range M.mulVecLin) = Fintype.card a := by
      have h1 := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
      rw [hrank, finrank_bot, add_zero, Module.finrank_pi] at h1
      have h2 : Matrix.rank M = Matrix.rank Mᵀ := (Matrix.rank_transpose M).symm
      rw [Matrix.rank, Matrix.rank] at h2
      simpa [h2] using h1
    have htop : LinearMap.range M.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hfin, Module.finrank_pi])
    intro u
    have hu : u ∈ LinearMap.range M.mulVecLin := htop ▸ Submodule.mem_top
    exact hu

/-- The set `Σ_{V̂,Ŵ}` of reduced-order models obtained by Petrov-Galerkin projection
(Section 3). -/
def reducedSystems {n r m p : Type*} {L : ℕ} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (V W : Matrix n r ℝ) : Set (DiscreteLTI r m p) :=
  {syshat | ∃ sys ∈ explainingSystems d nm, syshat = sys.petrovGalerkin V W}

theorem mem_reducedSystems_iff {n r m p : Type*} {L : ℕ} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (V W : Matrix n r ℝ) (syshat : DiscreteLTI r m p) :
    syshat ∈ reducedSystems d nm V W ↔
      ∃ sys ∈ explainingSystems d nm, syshat = sys.petrovGalerkin V W := by rfl

/-- Augmented Petrov-Galerkin right projector `V = blkdiag(V̂, I_m)` (Theorem 1). -/
def augRightProj {n r m : Type*} [DecidableEq m] (Vhat : Matrix n r ℝ) :
    Matrix (n ⊕ m) (r ⊕ m) ℝ :=
  Matrix.fromBlocks Vhat 0 0 (1 : Matrix m m ℝ)

theorem augRightProj_def {n r m : Type*} [DecidableEq m] (Vhat : Matrix n r ℝ) :
    augRightProj Vhat = Matrix.fromBlocks Vhat 0 0 (1 : Matrix m m ℝ) := by rfl

/-- Augmented Petrov-Galerkin left projector `W = blkdiag(Ŵ, I_p)` (Theorem 1). -/
def augLeftProj {n r p : Type*} [DecidableEq p] (What : Matrix n r ℝ) :
    Matrix (n ⊕ p) (r ⊕ p) ℝ :=
  Matrix.fromBlocks What 0 0 (1 : Matrix p p ℝ)

theorem augLeftProj_def {n r p : Type*} [DecidableEq p] (What : Matrix n r ℝ) :
    augLeftProj What = Matrix.fromBlocks What 0 0 (1 : Matrix p p ℝ) := by rfl

theorem petrovGalerkin_systemMatrix {n r m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p]
    (sys : DiscreteLTI n m p) (Vhat What : Matrix n r ℝ) :
    (sys.petrovGalerkin Vhat What).systemMatrix =
      (augLeftProj What)ᵀ * sys.systemMatrix * augRightProj Vhat := by
  rw [DiscreteLTI.systemMatrix_def, DiscreteLTI.systemMatrix_def, augLeftProj_def,
    augRightProj_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [DiscreteLTI.petrovGalerkin]

/-! ### Data Informativity for Generalized Lyapunov Balancing (Section 4.1) -/

/-- Definition 1 (`def:Lyap_balancing`): the data `(U_-, X, Y_-)` are informative for
generalized Lyapunov balancing (GLB) if all systems explaining the data admit common
generalized controllability and observability Gramians `P = Pᵀ > 0` and `Q = Qᵀ > 0`. -/
def IsInformativeForGLB {n m p : Type*} {L : ℕ} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L) : Prop :=
  ∃ P Q : Matrix n n ℝ,
    ∀ sys ∈ explainingSystems d nm, sys.IsGenCtrbGramian P ∧ sys.IsGenObsvGramian Q

theorem isInformativeForGLB_iff {n m p : Type*} {L : ℕ} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L) :
    IsInformativeForGLB d nm ↔
      ∃ P Q : Matrix n n ℝ,
        ∀ sys ∈ explainingSystems d nm, sys.IsGenCtrbGramian P ∧ sys.IsGenObsvGramian Q := by rfl

/-- Selection matrix `E_𝒞 = [[I_n, 0], [0, 0], [0, I_{n+m}]]` used in `N_𝒞` (Theorem 2). -/
def ctrbSelectMatrix (n m p : Type*) [DecidableEq n] [DecidableEq m] :
    Matrix ((n ⊕ p) ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
  Matrix.fromBlocks (stackRows (1 : Matrix n n ℝ) (0 : Matrix p n ℝ)) 0
    0 (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)

theorem ctrbSelectMatrix_def (n m p : Type*) [DecidableEq n] [DecidableEq m] :
    ctrbSelectMatrix n m p =
      Matrix.fromBlocks (stackRows (1 : Matrix n n ℝ) (0 : Matrix p n ℝ)) 0
        0 (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) := by rfl

/-- Reduced controllability data matrix `N_𝒞 = E_𝒞ᵀ N E_𝒞` (Theorem 2). -/
def ctrbDataMatrix {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p]
    (N : Matrix ((n ⊕ p) ⊕ (n ⊕ m)) ((n ⊕ p) ⊕ (n ⊕ m)) ℝ) :
    Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
  (ctrbSelectMatrix n m p)ᵀ * N * ctrbSelectMatrix n m p

theorem ctrbDataMatrix_def {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p]
    (N : Matrix ((n ⊕ p) ⊕ (n ⊕ m)) ((n ⊕ p) ⊕ (n ⊕ m)) ℝ) :
    ctrbDataMatrix N = (ctrbSelectMatrix n m p)ᵀ * N * ctrbSelectMatrix n m p := by rfl

/-- Selection matrix `E_𝒪 = [[I_n, 0], [0, 0], [0, I_{n+p}]]` used in `N_𝒪` (Theorem 2). -/
def obsvSelectMatrix (n m p : Type*) [DecidableEq n] [DecidableEq p] :
    Matrix ((n ⊕ m) ⊕ (n ⊕ p)) (n ⊕ (n ⊕ p)) ℝ :=
  Matrix.fromBlocks (stackRows (1 : Matrix n n ℝ) (0 : Matrix m n ℝ)) 0
    0 (1 : Matrix (n ⊕ p) (n ⊕ p) ℝ)

theorem obsvSelectMatrix_def (n m p : Type*) [DecidableEq n] [DecidableEq p] :
    obsvSelectMatrix n m p =
      Matrix.fromBlocks (stackRows (1 : Matrix n n ℝ) (0 : Matrix m n ℝ)) 0
        0 (1 : Matrix (n ⊕ p) (n ⊕ p) ℝ) := by rfl

/-- Reduced observability data matrix `N_𝒪 = E_𝒪ᵀ N^♯ E_𝒪` (Theorem 2). -/
noncomputable def obsvDataMatrix {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (N : Matrix ((n ⊕ p) ⊕ (n ⊕ m)) ((n ⊕ p) ⊕ (n ⊕ m)) ℝ) :
    Matrix (n ⊕ (n ⊕ p)) (n ⊕ (n ⊕ p)) ℝ :=
  (obsvSelectMatrix n m p)ᵀ * qmiDualMatrix N * obsvSelectMatrix n m p

theorem obsvDataMatrix_def {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (N : Matrix ((n ⊕ p) ⊕ (n ⊕ m)) ((n ⊕ p) ⊕ (n ⊕ m)) ℝ) :
    obsvDataMatrix N = (obsvSelectMatrix n m p)ᵀ * qmiDualMatrix N * obsvSelectMatrix n m p := by
  rfl

/-- Block-diagonal controllability LMI matrix `blkdiag(P, -P, -I_m) - α N_𝒞` (eq. (14)). -/
def ctrbLMIMatrix {n m : Type*} [DecidableEq m]
    (P : Matrix n n ℝ) (α : ℝ) (NC : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ) :
    Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
  Matrix.fromBlocks P 0 0 (Matrix.fromBlocks (-P) 0 0 (-(1 : Matrix m m ℝ))) - α • NC

theorem ctrbLMIMatrix_def {n m : Type*} [DecidableEq m]
    (P : Matrix n n ℝ) (α : ℝ) (NC : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ) :
    ctrbLMIMatrix P α NC =
      Matrix.fromBlocks P 0 0 (Matrix.fromBlocks (-P) 0 0 (-(1 : Matrix m m ℝ))) - α • NC := by
  rfl

/-- Block-diagonal observability LMI matrix `blkdiag(Q, -Q, -I_p) - β N_𝒪` (eq. (15)). -/
def obsvLMIMatrix {n p : Type*} [DecidableEq p]
    (Q : Matrix n n ℝ) (β : ℝ) (NO : Matrix (n ⊕ (n ⊕ p)) (n ⊕ (n ⊕ p)) ℝ) :
    Matrix (n ⊕ (n ⊕ p)) (n ⊕ (n ⊕ p)) ℝ :=
  Matrix.fromBlocks Q 0 0 (Matrix.fromBlocks (-Q) 0 0 (-(1 : Matrix p p ℝ))) - β • NO

theorem obsvLMIMatrix_def {n p : Type*} [DecidableEq p]
    (Q : Matrix n n ℝ) (β : ℝ) (NO : Matrix (n ⊕ (n ⊕ p)) (n ⊕ (n ⊕ p)) ℝ) :
    obsvLMIMatrix Q β NO =
      Matrix.fromBlocks Q 0 0 (Matrix.fromBlocks (-Q) 0 0 (-(1 : Matrix p p ℝ))) - β • NO := by
  rfl

/-! ### Bounded Real Inequality and A Priori / A Posteriori Error-Bound LMIs (Section 4.3) -/

/-- Bounded-real inequality matrix (19)/(20) for a discrete-time system `sys`:
`blkdiag(K, I_p) - [[A, B], [C, D]] blkdiag(K, γ⁻² I_m) [[A, B], [C, D]]ᵀ`. -/
noncomputable def boundedRealMatrix {n m p : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [DecidableEq p]
    (sys : DiscreteLTI n m p) (K : Matrix n n ℝ) (γ : ℝ) :
    Matrix (n ⊕ p) (n ⊕ p) ℝ :=
  Matrix.fromBlocks K 0 0 (1 : Matrix p p ℝ) -
    sys.systemMatrix * Matrix.fromBlocks K 0 0 ((γ ^ 2)⁻¹ • (1 : Matrix m m ℝ)) *
      sys.systemMatrixᵀ

theorem boundedRealMatrix_def {n m p : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [DecidableEq p]
    (sys : DiscreteLTI n m p) (K : Matrix n n ℝ) (γ : ℝ) :
    boundedRealMatrix sys K γ =
      Matrix.fromBlocks K 0 0 (1 : Matrix p p ℝ) -
        sys.systemMatrix * Matrix.fromBlocks K 0 0 ((γ ^ 2)⁻¹ • (1 : Matrix m m ℝ)) *
          sys.systemMatrixᵀ := by rfl

/-- Helper: 4-block diagonal matrix `blkdiag(M₁, M₂, M₃, M₄)` on `(a ⊕ b) ⊕ (c ⊕ d)`. -/
def blkdiag4 {a b c d a' b' c' d' : Type*}
    (M₁ : Matrix a a' ℝ) (M₂ : Matrix b b' ℝ)
    (M₃ : Matrix c c' ℝ) (M₄ : Matrix d d' ℝ) :
    Matrix ((a ⊕ b) ⊕ (c ⊕ d)) ((a' ⊕ b') ⊕ (c' ⊕ d')) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks M₁ 0 0 M₂) 0 0 (Matrix.fromBlocks M₃ 0 0 M₄)

theorem blkdiag4_def {a b c d a' b' c' d' : Type*}
    (M₁ : Matrix a a' ℝ) (M₂ : Matrix b b' ℝ)
    (M₃ : Matrix c c' ℝ) (M₄ : Matrix d d' ℝ) :
    blkdiag4 M₁ M₂ M₃ M₄ =
      Matrix.fromBlocks (Matrix.fromBlocks M₁ 0 0 M₂) 0 0 (Matrix.fromBlocks M₃ 0 0 M₄) := by rfl

/-- The a priori uniform error-bound LMI matrix (16) (`e:LMIs`) from Theorem 3 (`thm:maxG1G2`). -/
noncomputable def aPrioriLMIMatrix {n r m p : Type*}
    [DecidableEq m] [DecidableEq p]
    (N : Matrix ((n ⊕ p) ⊕ (n ⊕ m)) ((n ⊕ p) ⊕ (n ⊕ m)) ℝ)
    (NVW : Matrix ((r ⊕ p) ⊕ (r ⊕ m)) ((r ⊕ p) ⊕ (r ⊕ m)) ℝ)
    (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (δ η μ γ : ℝ) :
    Matrix (((n ⊕ p) ⊕ (n ⊕ m)) ⊕ ((r ⊕ p) ⊕ (r ⊕ m)))
      (((n ⊕ p) ⊕ (n ⊕ m)) ⊕ ((r ⊕ p) ⊕ (r ⊕ m))) ℝ :=
  let Θ₁₁ := blkdiag4 K.toBlocks₁₁ (((1 / 2 : ℝ) - μ) • (1 : Matrix p p ℝ))
    (-K.toBlocks₁₁) (-(γ ^ 2)⁻¹ • (1 : Matrix m m ℝ))
  let Θ₁₂ := blkdiag4 K.toBlocks₁₂ ((-μ) • (1 : Matrix p p ℝ))
    (-K.toBlocks₁₂) (-(γ ^ 2)⁻¹ • (1 : Matrix m m ℝ))
  let Θ₂₁ := blkdiag4 K.toBlocks₁₂ᵀ ((-μ) • (1 : Matrix p p ℝ))
    (-K.toBlocks₁₂ᵀ) (-(γ ^ 2)⁻¹ • (1 : Matrix m m ℝ))
  let Θ₂₂ := blkdiag4 K.toBlocks₂₂ (((1 / 2 : ℝ) - μ) • (1 : Matrix p p ℝ))
    (-K.toBlocks₂₂) (-(γ ^ 2)⁻¹ • (1 : Matrix m m ℝ))
  Matrix.fromBlocks Θ₁₁ Θ₁₂ Θ₂₁ Θ₂₂ - Matrix.fromBlocks (δ • N) 0 0 (η • NVW)

theorem aPrioriLMIMatrix_def {n r m p : Type*}
    [DecidableEq m] [DecidableEq p]
    (N : Matrix ((n ⊕ p) ⊕ (n ⊕ m)) ((n ⊕ p) ⊕ (n ⊕ m)) ℝ)
    (NVW : Matrix ((r ⊕ p) ⊕ (r ⊕ m)) ((r ⊕ p) ⊕ (r ⊕ m)) ℝ)
    (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (δ η μ γ : ℝ) :
    aPrioriLMIMatrix N NVW K δ η μ γ =
      let Θ₁₁ := blkdiag4 K.toBlocks₁₁ (((1 / 2 : ℝ) - μ) • (1 : Matrix p p ℝ))
        (-K.toBlocks₁₁) (-(γ ^ 2)⁻¹ • (1 : Matrix m m ℝ))
      let Θ₁₂ := blkdiag4 K.toBlocks₁₂ ((-μ) • (1 : Matrix p p ℝ))
        (-K.toBlocks₁₂) (-(γ ^ 2)⁻¹ • (1 : Matrix m m ℝ))
      let Θ₂₁ := blkdiag4 K.toBlocks₁₂ᵀ ((-μ) • (1 : Matrix p p ℝ))
        (-K.toBlocks₁₂ᵀ) (-(γ ^ 2)⁻¹ • (1 : Matrix m m ℝ))
      let Θ₂₂ := blkdiag4 K.toBlocks₂₂ (((1 / 2 : ℝ) - μ) • (1 : Matrix p p ℝ))
        (-K.toBlocks₂₂) (-(γ ^ 2)⁻¹ • (1 : Matrix m m ℝ))
      Matrix.fromBlocks Θ₁₁ Θ₁₂ Θ₂₁ Θ₂₂ - Matrix.fromBlocks (δ • N) 0 0 (η • NVW) := by rfl

/-- Block `Θ̄₁₁` of the a posteriori LMI (21) (`e:LMI_0`) in Proposition 3 / Appendix F. -/
noncomputable def aPosterioriTheta11 {n r m p : Type*} [Fintype r] [Fintype m]
    [DecidableEq m] [DecidableEq p]
    (sys₀ : DiscreteLTI r m p) (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (γ₀ : ℝ) :
    Matrix ((n ⊕ p) ⊕ (n ⊕ m)) ((n ⊕ p) ⊕ (n ⊕ m)) ℝ :=
  let g := (γ₀ ^ 2)⁻¹
  let B₁₁ : Matrix (n ⊕ p) (n ⊕ p) ℝ :=
    Matrix.fromBlocks K.toBlocks₁₁ 0 0
      ((1 : Matrix p p ℝ) - sys₀.C * K.toBlocks₂₂ * sys₀.Cᵀ - g • (sys₀.D * sys₀.Dᵀ))
  let B₁₂ : Matrix (n ⊕ p) (n ⊕ m) ℝ :=
    Matrix.fromBlocks 0 0 (sys₀.C * K.toBlocks₁₂ᵀ) (g • sys₀.D)
  let B₂₁ : Matrix (n ⊕ m) (n ⊕ p) ℝ :=
    Matrix.fromBlocks 0 (K.toBlocks₁₂ * sys₀.Cᵀ) 0 (g • sys₀.Dᵀ)
  let B₂₂ : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
    Matrix.fromBlocks (-K.toBlocks₁₁) 0 0 (-g • (1 : Matrix m m ℝ))
  Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂

theorem aPosterioriTheta11_def {n r m p : Type*} [Fintype r] [Fintype m]
    [DecidableEq m] [DecidableEq p]
    (sys₀ : DiscreteLTI r m p) (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (γ₀ : ℝ) :
    aPosterioriTheta11 sys₀ K γ₀ =
      let g := (γ₀ ^ 2)⁻¹
      let B₁₁ : Matrix (n ⊕ p) (n ⊕ p) ℝ :=
        Matrix.fromBlocks K.toBlocks₁₁ 0 0
          ((1 : Matrix p p ℝ) - sys₀.C * K.toBlocks₂₂ * sys₀.Cᵀ - g • (sys₀.D * sys₀.Dᵀ))
      let B₁₂ : Matrix (n ⊕ p) (n ⊕ m) ℝ :=
        Matrix.fromBlocks 0 0 (sys₀.C * K.toBlocks₁₂ᵀ) (g • sys₀.D)
      let B₂₁ : Matrix (n ⊕ m) (n ⊕ p) ℝ :=
        Matrix.fromBlocks 0 (K.toBlocks₁₂ * sys₀.Cᵀ) 0 (g • sys₀.Dᵀ)
      let B₂₂ : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
        Matrix.fromBlocks (-K.toBlocks₁₁) 0 0 (-g • (1 : Matrix m m ℝ))
      Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := by rfl

/-- Block `Θ̄₁₂` of the a posteriori LMI (21) (`e:LMI_0`) in Proposition 3 / Appendix F. -/
noncomputable def aPosterioriTheta12 {n r m p : Type*} [Fintype r] [Fintype m]
    (sys₀ : DiscreteLTI r m p) (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (γ₀ : ℝ) :
    Matrix ((n ⊕ p) ⊕ (n ⊕ m)) r ℝ :=
  let g := (γ₀ ^ 2)⁻¹
  stackRows
    (stackRows K.toBlocks₁₂ (sys₀.C * K.toBlocks₂₂ * sys₀.Aᵀ + g • (sys₀.D * sys₀.Bᵀ)))
    (stackRows (-K.toBlocks₁₂ * sys₀.Aᵀ) (-g • sys₀.Bᵀ))

theorem aPosterioriTheta12_def {n r m p : Type*} [Fintype r] [Fintype m]
    (sys₀ : DiscreteLTI r m p) (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (γ₀ : ℝ) :
    aPosterioriTheta12 sys₀ K γ₀ =
      let g := (γ₀ ^ 2)⁻¹
      stackRows
        (stackRows K.toBlocks₁₂ (sys₀.C * K.toBlocks₂₂ * sys₀.Aᵀ + g • (sys₀.D * sys₀.Bᵀ)))
        (stackRows (-K.toBlocks₁₂ * sys₀.Aᵀ) (-g • sys₀.Bᵀ)) := by rfl

/-- Block `Θ̄₂₂` of the a posteriori LMI (21) (`e:LMI_0`) in Proposition 3 / Appendix F. -/
noncomputable def aPosterioriTheta22 {n r m p : Type*} [Fintype r] [Fintype m]
    (sys₀ : DiscreteLTI r m p) (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (γ₀ : ℝ) :
    Matrix r r ℝ :=
  K.toBlocks₂₂ - sys₀.A * K.toBlocks₂₂ * sys₀.Aᵀ - (γ₀ ^ 2)⁻¹ • (sys₀.B * sys₀.Bᵀ)

theorem aPosterioriTheta22_def {n r m p : Type*} [Fintype r] [Fintype m]
    (sys₀ : DiscreteLTI r m p) (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (γ₀ : ℝ) :
    aPosterioriTheta22 sys₀ K γ₀ =
      K.toBlocks₂₂ - sys₀.A * K.toBlocks₂₂ * sys₀.Aᵀ - (γ₀ ^ 2)⁻¹ • (sys₀.B * sys₀.Bᵀ) := by rfl

/-- The a posteriori uniform error-bound LMI matrix (21) (`e:LMI_0`) from Proposition 3
(`prop:upper_boundG0`). -/
noncomputable def aPosterioriLMIMatrix {n r m p : Type*} [Fintype r] [Fintype m]
    [DecidableEq m] [DecidableEq p]
    (N : Matrix ((n ⊕ p) ⊕ (n ⊕ m)) ((n ⊕ p) ⊕ (n ⊕ m)) ℝ)
    (sys₀ : DiscreteLTI r m p) (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (δ γ₀ : ℝ) :
    Matrix (((n ⊕ p) ⊕ (n ⊕ m)) ⊕ r) (((n ⊕ p) ⊕ (n ⊕ m)) ⊕ r) ℝ :=
  Matrix.fromBlocks
    (aPosterioriTheta11 sys₀ K γ₀ - δ • N)
    (aPosterioriTheta12 sys₀ K γ₀)
    (aPosterioriTheta12 sys₀ K γ₀)ᵀ
    (aPosterioriTheta22 sys₀ K γ₀)

theorem aPosterioriLMIMatrix_def {n r m p : Type*} [Fintype r] [Fintype m]
    [DecidableEq m] [DecidableEq p]
    (N : Matrix ((n ⊕ p) ⊕ (n ⊕ m)) ((n ⊕ p) ⊕ (n ⊕ m)) ℝ)
    (sys₀ : DiscreteLTI r m p) (K : Matrix (n ⊕ r) (n ⊕ r) ℝ) (δ γ₀ : ℝ) :
    aPosterioriLMIMatrix N sys₀ K δ γ₀ =
      Matrix.fromBlocks
        (aPosterioriTheta11 sys₀ K γ₀ - δ • N)
        (aPosterioriTheta12 sys₀ K γ₀)
        (aPosterioriTheta12 sys₀ K γ₀)ᵀ
        (aPosterioriTheta22 sys₀ K γ₀) := by rfl

end Papers.arxiv_2109_11685
