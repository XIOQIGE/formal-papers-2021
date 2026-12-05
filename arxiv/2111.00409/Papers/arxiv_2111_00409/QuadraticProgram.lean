module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Kernel-based Impulse Response Identification with Side-Information on Steady-State Gain",
   arXiv:2111.00409 (v2), https://arxiv.org/abs/2111.00409. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2111_00409.Representer

/-!
# Gram Matrix, Finite-Dimensional Convex Program, KKT System, and Evaluation Metrics

This module formalizes the augmented representer family `(φ₀, φ₁, …, φ_{n_I})`, the Gram matrix
`Φ` (via Mathlib's `Matrix.gram ℝ`), the evaluation submatrix `A`, the first column `a₀`, the
parametric expansion `g = ∑_{j=0}^{n_I} x_j φ_j`, the finite-dimensional steady-state convex
program (both real and extended-real endpoints `EReal`), the equality-constrained quadratic program
and its Karush–Kuhn–Tucker (KKT) linear system (both existence of Lagrange multipliers without
linear independence and the unique closed-form solution under linear independence), and the
cross-validation and R-squared fit metrics from Sections IV-D, V-C, and VI of Mohammad Khosravi and
Roy S. Smith, *"Kernel-based Impulse Response Identification with Side-Information on Steady-State
Gain"* (`arXiv:2111.00409v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_00409.augBasis`, `Papers.arxiv_2111_00409.gramMatrixPhi`,
  `Papers.arxiv_2111_00409.subMatrixA`, `Papers.arxiv_2111_00409.firstColA0`, and
  `Papers.arxiv_2111_00409.paramExpansion`: the augmented representer family, the Gram matrix `Φ`,
  the submatrix `A`, the first column `a₀`, and the parametric expansion `g = ∑ x_j φ_j`.
* `Papers.arxiv_2111_00409.finiteDimConstraintSet`,
  `Papers.arxiv_2111_00409.finiteDimConstraintSetEReal`, and
  `Papers.arxiv_2111_00409.finiteDimObjective`: the finite-dimensional steady-state
  constraint sets and convex program objective `ℓ(A x, y) + λ ρ((xᵀ Φ x)^{1/2})`.
* `Papers.arxiv_2111_00409.quadMatrixQ`, `Papers.arxiv_2111_00409.quadProgramObj`,
  `Papers.arxiv_2111_00409.SatisfiesKKT`,
  `Papers.arxiv_2111_00409.exists_satisfiesKKT_of_isMinOn_quadProgramObj`, and
  `Papers.arxiv_2111_00409.isMinOn_quadProgramObj_iff_exists_satisfiesKKT`: the quadratic program
  matrix `Q = Aᵀ A + λ Φ`, quadratic objective, KKT linear system, and necessary and sufficient KKT
  optimality without assuming linear independence of `φ₀, …, φ_{n_I}`.
* `Papers.arxiv_2111_00409.closedFormXStar`, `Papers.arxiv_2111_00409.closedFormGammaStar`,
  `Papers.arxiv_2111_00409.isMinOn_quadProgramObj_closedFormXStar`, and
  `Papers.arxiv_2111_00409.printedEq35XStar`: the unique closed-form KKT solution under linear
  independence and the printed formula with final factor `Q a₀`.
* `Papers.arxiv_2111_00409.validationMetric` and `Papers.arxiv_2111_00409.fitMetric`: the
  cross-validation prediction error metric `v(θ)` and the R-squared fit metric `fit(g)`.

## Source correspondence

* `sec_04_MainOptimization.tex`, `\label{eqn:norm_g_x}`:
  `gramMatrixPhi`, `subMatrixA`, `firstColA0`, `paramExpansion`, `inner_phiZero_paramExpansion`,
  `inner_phi_paramExpansion`, `norm_paramExpansion_sq`, `finiteDimConstraintSet`,
  `finiteDimConstraintSetEReal`, `finiteDimObjective`.
* `sec_04_MainOptimization.tex` (`\label{cor:main_thm_SE}`, line 377; `\label{eqn:QP_KKT}`) and
  `sec_99_Appendix.tex` (`\label{sec:appendix_proof_main_thm_SE}`,
  line 526; `\label{eqn:opt_dc_gain_4}`):
  `quadMatrixQ`, `quadProgramObj`, `SatisfiesKKT`, `exists_satisfiesKKT_of_isMinOn_quadProgramObj`,
  `isMinOn_quadProgramObj_iff_exists_satisfiesKKT`, `closedFormXStar`, `closedFormGammaStar`,
  `satisfiesKKT_iff_eq_closedForm`, `isMinOn_quadProgramObj_closedFormXStar`, `printedEq35XStar`,
  `firstColA0_dot_printedEq35XStar_ne`.
* `sec_05_SettingUpOptimization.tex`, `\label{eqn:v_model_evaluation_metric}`: `validationMetric`.
* `sec_07_Numerical.tex`, `\label{eqn:R2}`: `fitMetric`.

## Formalization notes

* **Section IV-D, Corollary `\ref{cor:main_thm_SE}` (`sec_04_MainOptimization.tex`, lines
  396–403, `arXiv:2111.00409v2`)**:
  The printed closed-form vector `x⋆` writes `Q a₀` in the final rank-one correction term instead
  of `Q⁻¹ a₀`. Solving `Q x + γ a₀ = Aᵀ y` with `a₀ᵀ x = δ` yields `closedFormXStar` (with final
  factor `Q⁻¹ a₀`); whenever `δ ≠ a₀ᵀ Q⁻¹ Aᵀ y` and `a₀ᵀ Q a₀ ≠ a₀ᵀ Q⁻¹ a₀`, the printed formula
  `printedEq35XStar` violates the constraint `a₀ᵀ x = δ` (`firstColA0_dot_printedEq35XStar_ne`).
-/

public section

namespace Papers.arxiv_2111_00409

open scoped InnerProductSpace RealInnerProductSpace BigOperators Matrix

/-! ### Section 1: Gram Matrix `Φ`, Evaluation Submatrix `A`, and Finite-Dimensional Program -/

section GramAndFiniteDimProgram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {nI : ℕ}

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- The augmented family `(φ₀, φ₁, …, φ_{n_I}) : Fin (n_I + 1) → H` combining the steady-state
gain representer `φ₀` at index `0` with the input-convolution representers `φ : Fin n_I → H`. -/
def augBasis (φ₀ : H) (φ : Fin nI → H) : Fin (nI + 1) → H :=
  Fin.cons φ₀ φ

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- Definitional expansion of `augBasis`. -/
theorem augBasis_def (φ₀ : H) (φ : Fin nI → H) :
    augBasis φ₀ φ = Fin.cons φ₀ φ := by rfl

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
@[simp, grind =]
theorem augBasis_zero (φ₀ : H) (φ : Fin nI → H) :
    augBasis φ₀ φ 0 = φ₀ := by rfl

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
@[simp, grind =]
theorem augBasis_succ (φ₀ : H) (φ : Fin nI → H) (i : Fin nI) :
    augBasis φ₀ φ i.succ = φ i := by rfl

/-- The `(n_I + 1) × (n_I + 1)` Gram matrix `Φ_{i,j} = ⟪φ_i, φ_j⟫_H` for `i, j ∈ {0, …, n_I}`,
defined via Mathlib's `Matrix.gram ℝ (augBasis φ₀ φ)`. -/
abbrev gramMatrixPhi (φ₀ : H) (φ : Fin nI → H) : Matrix (Fin (nI + 1)) (Fin (nI + 1)) ℝ :=
  Matrix.gram ℝ (augBasis φ₀ φ)

/-- Definitional expansion of `gramMatrixPhi`. -/
theorem gramMatrixPhi_def (φ₀ : H) (φ : Fin nI → H) :
    gramMatrixPhi φ₀ φ = Matrix.gram ℝ (augBasis φ₀ φ) := by rfl

/-- Entrywise expansion of the Gram matrix `gramMatrixPhi`. -/
@[grind =]
theorem gramMatrixPhi_apply (φ₀ : H) (φ : Fin nI → H) (i j : Fin (nI + 1)) :
    gramMatrixPhi φ₀ φ i j = ⟪augBasis φ₀ φ i, augBasis φ₀ φ j⟫_ℝ :=
  Matrix.gram_apply (𝕜 := ℝ) (augBasis φ₀ φ) i j

/-- The `n_I × (n_I + 1)` evaluation submatrix `A_{i,j} = ⟪φ_i, φ_j⟫_H` for
`i ∈ {1, …, n_I}` and `j ∈ {0, …, n_I}`. -/
def subMatrixA (φ₀ : H) (φ : Fin nI → H) : Matrix (Fin nI) (Fin (nI + 1)) ℝ :=
  Matrix.of fun i j ↦ ⟪φ i, augBasis φ₀ φ j⟫_ℝ

/-- Definitional expansion of `subMatrixA`. -/
theorem subMatrixA_def (φ₀ : H) (φ : Fin nI → H) :
    subMatrixA φ₀ φ = Matrix.of fun i j ↦ ⟪φ i, augBasis φ₀ φ j⟫_ℝ := by rfl

@[simp, grind =]
theorem subMatrixA_apply (φ₀ : H) (φ : Fin nI → H) (i : Fin nI) (j : Fin (nI + 1)) :
    subMatrixA φ₀ φ i j = ⟪φ i, augBasis φ₀ φ j⟫_ℝ := by rfl

/-- `subMatrixA` is the submatrix of `gramMatrixPhi` consisting of rows `1, …, n_I`. -/
theorem subMatrixA_eq_gramMatrixPhi_succ (φ₀ : H) (φ : Fin nI → H)
    (i : Fin nI) (j : Fin (nI + 1)) :
    subMatrixA φ₀ φ i j = gramMatrixPhi φ₀ φ i.succ j := by
  simp only [subMatrixA_apply, gramMatrixPhi_apply, augBasis_succ]

/-- The first column / row vector `a₀ ∈ ℝ^{n_I + 1}` of the Gram matrix `Φ`, defined by
`(a₀)_j = ⟪φ₀, φ_j⟫_H`. -/
def firstColA0 (φ₀ : H) (φ : Fin nI → H) : Fin (nI + 1) → ℝ :=
  fun j ↦ ⟪φ₀, augBasis φ₀ φ j⟫_ℝ

/-- Definitional expansion of `firstColA0`. -/
theorem firstColA0_def (φ₀ : H) (φ : Fin nI → H) :
    firstColA0 φ₀ φ = fun j ↦ ⟪φ₀, augBasis φ₀ φ j⟫_ℝ := by rfl

@[simp, grind =]
theorem firstColA0_apply (φ₀ : H) (φ : Fin nI → H) (j : Fin (nI + 1)) :
    firstColA0 φ₀ φ j = ⟪φ₀, augBasis φ₀ φ j⟫_ℝ := by rfl

/-- `firstColA0` coincides with the `0`-th row and `0`-th column of `gramMatrixPhi`. -/
theorem firstColA0_eq_gramMatrixPhi_zero (φ₀ : H) (φ : Fin nI → H) (j : Fin (nI + 1)) :
    firstColA0 φ₀ φ j = gramMatrixPhi φ₀ φ 0 j := by
  simp only [firstColA0_apply, gramMatrixPhi_apply, augBasis_zero]

/-- Whenever `φ₀ ≠ 0`, the first column `a₀ = firstColA0 φ₀ φ` is non-zero. -/
theorem firstColA0_ne_zero_of_phiZero_ne_zero {φ₀ : H} (hφ₀ : φ₀ ≠ 0) (φ : Fin nI → H) :
    firstColA0 φ₀ φ ≠ 0 := by
  intro hzero
  have h0 : firstColA0 φ₀ φ 0 = 0 := congrFun hzero 0
  simp only [firstColA0_apply, augBasis_zero, inner_self_eq_zero] at h0
  exact hφ₀ h0

/-- The parametric linear combination `g(x) = ∑_{j=0}^{n_I} x_j φ_j ∈ H` of the augmented
representer family. -/
def paramExpansion (φ₀ : H) (φ : Fin nI → H) (x : Fin (nI + 1) → ℝ) : H :=
  ∑ j : Fin (nI + 1), x j • augBasis φ₀ φ j

/-- Definitional expansion of `paramExpansion`. -/
theorem paramExpansion_def (φ₀ : H) (φ : Fin nI → H) (x : Fin (nI + 1) → ℝ) :
    paramExpansion φ₀ φ x = ∑ j : Fin (nI + 1), x j • augBasis φ₀ φ j := by rfl

@[simp, grind =]
theorem paramExpansion_zero (φ₀ : H) (φ : Fin nI → H) :
    paramExpansion φ₀ φ 0 = 0 := by simp [paramExpansion]

/-- Linearity of `paramExpansion` with respect to vector addition. -/
theorem paramExpansion_add (φ₀ : H) (φ : Fin nI → H) (x y : Fin (nI + 1) → ℝ) :
    paramExpansion φ₀ φ (x + y) = paramExpansion φ₀ φ x + paramExpansion φ₀ φ y := by
  simp [paramExpansion, add_smul, Finset.sum_add_distrib]

/-- Linearity of `paramExpansion` with respect to vector subtraction. -/
theorem paramExpansion_sub (φ₀ : H) (φ : Fin nI → H) (x y : Fin (nI + 1) → ℝ) :
    paramExpansion φ₀ φ (x - y) = paramExpansion φ₀ φ x - paramExpansion φ₀ φ y := by
  simp [paramExpansion, sub_smul, Finset.sum_sub_distrib]

/-- Linearity of `paramExpansion` with respect to scalar multiplication. -/
theorem paramExpansion_smul (φ₀ : H) (φ : Fin nI → H) (c : ℝ) (x : Fin (nI + 1) → ℝ) :
    paramExpansion φ₀ φ (c • x) = c • paramExpansion φ₀ φ x := by
  simp [paramExpansion, mul_smul, Finset.smul_sum]

/-- Every parametric expansion `paramExpansion φ₀ φ x` belongs to
`representerSubspace (augBasis φ₀ φ)`. -/
theorem paramExpansion_mem_representerSubspace (φ₀ : H) (φ : Fin nI → H)
    (x : Fin (nI + 1) → ℝ) :
    paramExpansion φ₀ φ x ∈ representerSubspace (augBasis φ₀ φ) :=
  Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ (x j) (mem_representerSubspace_self (augBasis φ₀ φ) j)

/-- An element `g ∈ H` lies in `representerSubspace (augBasis φ₀ φ)` if and only if it has the
parametric form `g = paramExpansion φ₀ φ x` for some `x ∈ ℝ^{n_I + 1}`. -/
theorem mem_representerSubspace_augBasis_iff (φ₀ : H) (φ : Fin nI → H) (g : H) :
    g ∈ representerSubspace (augBasis φ₀ φ) ↔
      ∃ x : Fin (nI + 1) → ℝ, g = paramExpansion φ₀ φ x := by
  rw [representerSubspace_def, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩⟩

/-- For `g = paramExpansion φ₀ φ x`, the steady-state inner product satisfies
`⟪φ₀, g⟫_H = a₀ᵀ x`. -/
@[simp, grind =]
theorem inner_phiZero_paramExpansion (φ₀ : H) (φ : Fin nI → H) (x : Fin (nI + 1) → ℝ) :
    ⟪φ₀, paramExpansion φ₀ φ x⟫_ℝ = firstColA0 φ₀ φ ⬝ᵥ x := by
  rw [paramExpansion, inner_sum]
  simp only [real_inner_smul_right, dotProduct, firstColA0, mul_comm]

/-- For `g = paramExpansion φ₀ φ x`, the vector of evaluation inner products
`[⟪φ_i, g⟫_H]_{i=1}^{n_I}` equals `A x`. -/
theorem inner_phi_paramExpansion (φ₀ : H) (φ : Fin nI → H) (x : Fin (nI + 1) → ℝ) :
    (fun i : Fin nI ↦ ⟪φ i, paramExpansion φ₀ φ x⟫_ℝ) = (subMatrixA φ₀ φ).mulVec x := by
  ext i
  rw [paramExpansion, inner_sum]
  simp only [real_inner_smul_right, Matrix.mulVec, dotProduct, subMatrixA, Matrix.of_apply,
    mul_comm]

@[simp]
theorem inner_phi_paramExpansion_apply (φ₀ : H) (φ : Fin nI → H) (x : Fin (nI + 1) → ℝ)
    (i : Fin nI) :
    ⟪φ i, paramExpansion φ₀ φ x⟫_ℝ = (subMatrixA φ₀ φ).mulVec x i :=
  congrFun (inner_phi_paramExpansion φ₀ φ x) i

/-- For `g = paramExpansion φ₀ φ x`, the squared Hilbert-space norm satisfies `‖g‖_H² = xᵀ Φ x`,
obtained from Mathlib's `Matrix.star_dotProduct_gram_mulVec`. -/
theorem norm_paramExpansion_sq (φ₀ : H) (φ : Fin nI → H) (x : Fin (nI + 1) → ℝ) :
    ‖paramExpansion φ₀ φ x‖ ^ 2 = x ⬝ᵥ (gramMatrixPhi φ₀ φ).mulVec x := by
  have h := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) (augBasis φ₀ φ) x x
  simpa only [star_trivial, ← real_inner_self_eq_norm_sq, paramExpansion_def] using h.symm

/-- The Hilbert-space norm of `paramExpansion φ₀ φ x` equals `√(xᵀ Φ x)`. -/
theorem norm_paramExpansion (φ₀ : H) (φ : Fin nI → H) (x : Fin (nI + 1) → ℝ) :
    ‖paramExpansion φ₀ φ x‖ = Real.sqrt (x ⬝ᵥ (gramMatrixPhi φ₀ φ).mulVec x) := by
  rw [← norm_paramExpansion_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The finite-dimensional steady-state constraint set
`{x ∈ ℝ^{n_I + 1} | a₀ᵀ x ∈ [δ_low, δ_high]}`. -/
def finiteDimConstraintSet (φ₀ : H) (φ : Fin nI → H) (δ_low δ_high : ℝ) :
    Set (Fin (nI + 1) → ℝ) :=
  {x | firstColA0 φ₀ φ ⬝ᵥ x ∈ Set.Icc δ_low δ_high}

/-- Definitional expansion of `finiteDimConstraintSet`. -/
theorem finiteDimConstraintSet_def (φ₀ : H) (φ : Fin nI → H) (δ_low δ_high : ℝ) :
    finiteDimConstraintSet φ₀ φ δ_low δ_high =
      {x | firstColA0 φ₀ φ ⬝ᵥ x ∈ Set.Icc δ_low δ_high} := by rfl

@[simp, grind =]
theorem mem_finiteDimConstraintSet_iff (φ₀ : H) (φ : Fin nI → H) (δ_low δ_high : ℝ)
    (x : Fin (nI + 1) → ℝ) :
    x ∈ finiteDimConstraintSet φ₀ φ δ_low δ_high ↔
      firstColA0 φ₀ φ ⬝ᵥ x ∈ Set.Icc δ_low δ_high := by rfl

/-- The extended-real finite-dimensional steady-state constraint set
`{x ∈ ℝ^{n_I + 1} | (a₀ᵀ x : EReal) ∈ [δ_low, δ_high]}` allowing `⊥` (`-∞`) and `⊤` (`+∞`)
endpoints. -/
def finiteDimConstraintSetEReal (φ₀ : H) (φ : Fin nI → H) (δ_low δ_high : EReal) :
    Set (Fin (nI + 1) → ℝ) :=
  {x | ((firstColA0 φ₀ φ ⬝ᵥ x : ℝ) : EReal) ∈ Set.Icc δ_low δ_high}

/-- Definitional expansion of `finiteDimConstraintSetEReal`. -/
theorem finiteDimConstraintSetEReal_def (φ₀ : H) (φ : Fin nI → H) (δ_low δ_high : EReal) :
    finiteDimConstraintSetEReal φ₀ φ δ_low δ_high =
      {x | ((firstColA0 φ₀ φ ⬝ᵥ x : ℝ) : EReal) ∈ Set.Icc δ_low δ_high} := by rfl

@[simp, grind =]
theorem mem_finiteDimConstraintSetEReal_iff (φ₀ : H) (φ : Fin nI → H)
    (δ_low δ_high : EReal) (x : Fin (nI + 1) → ℝ) :
    x ∈ finiteDimConstraintSetEReal φ₀ φ δ_low δ_high ↔
      ((firstColA0 φ₀ φ ⬝ᵥ x : ℝ) : EReal) ∈ Set.Icc δ_low δ_high := by rfl

/-- For finite real endpoints, `finiteDimConstraintSetEReal` agrees with
`finiteDimConstraintSet`. -/
theorem finiteDimConstraintSetEReal_coe (φ₀ : H) (φ : Fin nI → H) (δ_low δ_high : ℝ) :
    finiteDimConstraintSetEReal φ₀ φ (δ_low : EReal) (δ_high : EReal) =
      finiteDimConstraintSet φ₀ φ δ_low δ_high := by
  ext x
  simp [finiteDimConstraintSetEReal_def, finiteDimConstraintSet_def]

/-- The finite-dimensional convex program objective `ℓ(A x, y) + λ ρ((xᵀ Φ x)^{1/2})`. -/
noncomputable def finiteDimObjective (φ₀ : H) (φ : Fin nI → H)
    (ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ) (y : Fin nI → ℝ) (lam : ℝ) (ρ : ℝ → ℝ)
    (x : Fin (nI + 1) → ℝ) : ℝ :=
  ℓ ((subMatrixA φ₀ φ).mulVec x) y +
    lam * ρ (Real.sqrt (x ⬝ᵥ (gramMatrixPhi φ₀ φ).mulVec x))

/-- Definitional expansion of `finiteDimObjective`. -/
theorem finiteDimObjective_def (φ₀ : H) (φ : Fin nI → H)
    (ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ) (y : Fin nI → ℝ) (lam : ℝ) (ρ : ℝ → ℝ)
    (x : Fin (nI + 1) → ℝ) :
    finiteDimObjective φ₀ φ ℓ y lam ρ x =
      ℓ ((subMatrixA φ₀ φ).mulVec x) y +
        lam * ρ (Real.sqrt (x ⬝ᵥ (gramMatrixPhi φ₀ φ).mulVec x)) := by rfl

/-- Bridge identity from the infinite-dimensional objective on `g = paramExpansion φ₀ φ x` to the
finite-dimensional objective `finiteDimObjective`. -/
theorem finiteDimObjective_eq_paramExpansion (φ₀ : H) (φ : Fin nI → H)
    (ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ) (y : Fin nI → ℝ) (lam : ℝ) (ρ : ℝ → ℝ)
    (x : Fin (nI + 1) → ℝ) :
    finiteDimObjective φ₀ φ ℓ y lam ρ x =
      ℓ (fun i ↦ ⟪φ i, paramExpansion φ₀ φ x⟫_ℝ) y +
        lam * radialRegularizer ρ (paramExpansion φ₀ φ x) := by
  rw [finiteDimObjective, inner_phi_paramExpansion, radialRegularizer_apply, norm_paramExpansion]

end GramAndFiniteDimProgram

/-! ### Section 2: Quadratic Program, KKT System, and Closed-Form Solution -/

section QuadraticProgramKKT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {nI : ℕ}

/-- The quadratic program matrix `Q = Aᵀ A + λ Φ ∈ ℝ^{(n_I + 1) × (n_I + 1)}`. -/
def quadMatrixQ (φ₀ : H) (φ : Fin nI → H) (lam : ℝ) :
    Matrix (Fin (nI + 1)) (Fin (nI + 1)) ℝ :=
  (subMatrixA φ₀ φ)ᵀ * subMatrixA φ₀ φ + lam • gramMatrixPhi φ₀ φ

/-- Definitional expansion of `quadMatrixQ`. -/
theorem quadMatrixQ_def (φ₀ : H) (φ : Fin nI → H) (lam : ℝ) :
    quadMatrixQ φ₀ φ lam =
      (subMatrixA φ₀ φ)ᵀ * subMatrixA φ₀ φ + lam • gramMatrixPhi φ₀ φ := by rfl

/-- The matrix `Q = quadMatrixQ φ₀ φ lam` is symmetric. -/
theorem isSymm_quadMatrixQ (φ₀ : H) (φ : Fin nI → H) (lam : ℝ) :
    (quadMatrixQ φ₀ φ lam).IsSymm := by
  have hsymm : (gramMatrixPhi φ₀ φ)ᵀ = gramMatrixPhi φ₀ φ := by
    simpa using (Matrix.isHermitian_gram ℝ (augBasis φ₀ φ)).eq
  rw [quadMatrixQ, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul, hsymm]

/-- The matrix `Q = quadMatrixQ φ₀ φ lam` is Hermitian over `ℝ`. -/
theorem isHermitian_quadMatrixQ (φ₀ : H) (φ : Fin nI → H) (lam : ℝ) :
    (quadMatrixQ φ₀ φ lam).IsHermitian :=
  isSymm_quadMatrixQ φ₀ φ lam

/-- Bilinear expansion of `u ⬝ᵥ (quadMatrixQ φ₀ φ lam).mulVec v`. -/
theorem dotProduct_quadMatrixQ_mulVec (φ₀ : H) (φ : Fin nI → H) (lam : ℝ)
    (u v : Fin (nI + 1) → ℝ) :
    u ⬝ᵥ (quadMatrixQ φ₀ φ lam).mulVec v =
      (subMatrixA φ₀ φ).mulVec u ⬝ᵥ (subMatrixA φ₀ φ).mulVec v +
        lam * (u ⬝ᵥ (gramMatrixPhi φ₀ φ).mulVec v) := by
  rw [quadMatrixQ, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Quadratic-form expansion of `d ⬝ᵥ (quadMatrixQ φ₀ φ lam).mulVec d` in terms of
`empiricalLossSq` and `‖paramExpansion φ₀ φ d‖²`. -/
theorem self_dotProduct_quadMatrixQ_mulVec (φ₀ : H) (φ : Fin nI → H) (lam : ℝ)
    (d : Fin (nI + 1) → ℝ) :
    d ⬝ᵥ (quadMatrixQ φ₀ φ lam).mulVec d =
      empiricalLossSq ((subMatrixA φ₀ φ).mulVec d) 0 +
        lam * ‖paramExpansion φ₀ φ d‖ ^ 2 := by
  rw [dotProduct_quadMatrixQ_mulVec, norm_paramExpansion_sq]
  congr 1
  simp [empiricalLossSq_def, dotProduct, pow_two]

/-- For `0 ≤ lam`, `quadMatrixQ φ₀ φ lam` is positive semidefinite. -/
theorem posSemidef_quadMatrixQ (φ₀ : H) (φ : Fin nI → H) {lam : ℝ} (hlam : 0 ≤ lam) :
    (quadMatrixQ φ₀ φ lam).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_quadMatrixQ φ₀ φ lam) fun d ↦ ?_
  change 0 ≤ d ⬝ᵥ (quadMatrixQ φ₀ φ lam).mulVec d
  rw [self_dotProduct_quadMatrixQ_mulVec]
  exact add_nonneg (empiricalLossSq_nonneg _ _) (mul_nonneg hlam (sq_nonneg _))

/-- The finite-dimensional quadratic program objective `‖A x - y‖² + λ xᵀ Φ x`. -/
def quadProgramObj (φ₀ : H) (φ : Fin nI → H) (y : Fin nI → ℝ) (lam : ℝ)
    (x : Fin (nI + 1) → ℝ) : ℝ :=
  empiricalLossSq ((subMatrixA φ₀ φ).mulVec x) y +
    lam * (x ⬝ᵥ (gramMatrixPhi φ₀ φ).mulVec x)

/-- Definitional expansion of `quadProgramObj`. -/
theorem quadProgramObj_def (φ₀ : H) (φ : Fin nI → H) (y : Fin nI → ℝ) (lam : ℝ)
    (x : Fin (nI + 1) → ℝ) :
    quadProgramObj φ₀ φ y lam x =
      empiricalLossSq ((subMatrixA φ₀ φ).mulVec x) y +
        lam * (x ⬝ᵥ (gramMatrixPhi φ₀ φ).mulVec x) := by rfl

/-- The KKT linear system `Q x + γ a₀ = Aᵀ y` and `a₀ᵀ x = δ` for the equality-constrained
quadratic program. -/
def SatisfiesKKT (φ₀ : H) (φ : Fin nI → H) (y : Fin nI → ℝ) (lam δ : ℝ)
    (x : Fin (nI + 1) → ℝ) (γ : ℝ) : Prop :=
  (quadMatrixQ φ₀ φ lam).mulVec x + γ • firstColA0 φ₀ φ = (subMatrixA φ₀ φ)ᵀ.mulVec y ∧
    firstColA0 φ₀ φ ⬝ᵥ x = δ

/-- Definitional expansion of `SatisfiesKKT`. -/
@[simp, grind =]
theorem satisfiesKKT_iff (φ₀ : H) (φ : Fin nI → H) (y : Fin nI → ℝ) (lam δ : ℝ)
    (x : Fin (nI + 1) → ℝ) (γ : ℝ) :
    SatisfiesKKT φ₀ φ y lam δ x γ ↔
      (quadMatrixQ φ₀ φ lam).mulVec x + γ • firstColA0 φ₀ φ = (subMatrixA φ₀ φ)ᵀ.mulVec y ∧
        firstColA0 φ₀ φ ⬝ᵥ x = δ := by rfl

private lemma empiricalLossSq_eq_dotProduct {n : ℕ} (pred y : Fin n → ℝ) :
    empiricalLossSq pred y = (pred - y) ⬝ᵥ (pred - y) := by
  simp [empiricalLossSq_def, dotProduct, pow_two]

private lemma dotProduct_self_sub_self {n : ℕ} (a b : Fin n → ℝ) :
    a ⬝ᵥ a - b ⬝ᵥ b = (a - b) ⬝ᵥ (a - b) + 2 * ((a - b) ⬝ᵥ b) := by
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm b a]; ring

private lemma quadForm_sub_quadForm {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm)
    (x xStar : Fin m → ℝ) :
    x ⬝ᵥ M.mulVec x - xStar ⬝ᵥ M.mulVec xStar =
      (x - xStar) ⬝ᵥ M.mulVec (x - xStar) + 2 * ((x - xStar) ⬝ᵥ M.mulVec xStar) := by
  have hcomm : xStar ⬝ᵥ M.mulVec x = x ⬝ᵥ M.mulVec xStar := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hcomm]; ring

private lemma mulVec_dotProduct_eq (A : Matrix (Fin nI) (Fin (nI + 1)) ℝ)
    (u : Fin (nI + 1) → ℝ) (w : Fin nI → ℝ) :
    A.mulVec u ⬝ᵥ w = u ⬝ᵥ Aᵀ.mulVec w := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Exact second-order Taylor expansion of `quadProgramObj` around any point `xStar`. -/
theorem quadProgramObj_sub_eq (φ₀ : H) (φ : Fin nI → H) (y : Fin nI → ℝ) (lam : ℝ)
    (x xStar : Fin (nI + 1) → ℝ) :
    quadProgramObj φ₀ φ y lam x - quadProgramObj φ₀ φ y lam xStar =
      (x - xStar) ⬝ᵥ (quadMatrixQ φ₀ φ lam).mulVec (x - xStar) +
        2 * ((x - xStar) ⬝ᵥ
          ((quadMatrixQ φ₀ φ lam).mulVec xStar - (subMatrixA φ₀ φ)ᵀ.mulVec y)) := by
  simp only [quadProgramObj, empiricalLossSq_eq_dotProduct]
  have hdiffA :
      ((subMatrixA φ₀ φ).mulVec x - y) - ((subMatrixA φ₀ φ).mulVec xStar - y) =
        (subMatrixA φ₀ φ).mulVec (x - xStar) := by
    rw [sub_sub_sub_cancel_right, ← Matrix.mulVec_sub]
  have hloss :
      ((subMatrixA φ₀ φ).mulVec x - y) ⬝ᵥ ((subMatrixA φ₀ φ).mulVec x - y) -
          ((subMatrixA φ₀ φ).mulVec xStar - y) ⬝ᵥ ((subMatrixA φ₀ φ).mulVec xStar - y) =
        (subMatrixA φ₀ φ).mulVec (x - xStar) ⬝ᵥ (subMatrixA φ₀ φ).mulVec (x - xStar) +
          2 * ((x - xStar) ⬝ᵥ
            (((subMatrixA φ₀ φ)ᵀ * subMatrixA φ₀ φ).mulVec xStar -
              (subMatrixA φ₀ φ)ᵀ.mulVec y)) := by
    rw [dotProduct_self_sub_self, hdiffA]
    congr 2
    rw [mulVec_dotProduct_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  have hgram_symm : (gramMatrixPhi φ₀ φ).IsSymm := by
    simpa [Matrix.IsSymm] using (Matrix.isHermitian_gram ℝ (augBasis φ₀ φ)).eq
  have hreg := congrArg (lam * ·) (quadForm_sub_quadForm hgram_symm x xStar)
  have hQ_quad := dotProduct_quadMatrixQ_mulVec φ₀ φ lam (x - xStar) (x - xStar)
  have hQ_lin :
      (x - xStar) ⬝ᵥ
          ((quadMatrixQ φ₀ φ lam).mulVec xStar - (subMatrixA φ₀ φ)ᵀ.mulVec y) =
        (x - xStar) ⬝ᵥ
            (((subMatrixA φ₀ φ)ᵀ * subMatrixA φ₀ φ).mulVec xStar -
              (subMatrixA φ₀ φ)ᵀ.mulVec y) +
          lam * ((x - xStar) ⬝ᵥ (gramMatrixPhi φ₀ φ).mulVec xStar) := by
    rw [quadMatrixQ, Matrix.add_mulVec, Matrix.smul_mulVec]
    simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  linarith

/-- If `(xStar, γStar)` satisfies `SatisfiesKKT φ₀ φ y lam δ xStar γStar`, then for every feasible
`x` (`a₀ᵀ x = δ`), the objective difference equals the quadratic form
`(x - xStar)ᵀ Q (x - xStar)`. -/
theorem quadProgramObj_sub_of_satisfiesKKT {φ₀ : H} {φ : Fin nI → H} {y : Fin nI → ℝ}
    {lam δ : ℝ} {xStar : Fin (nI + 1) → ℝ} {γStar : ℝ}
    (hkkt : SatisfiesKKT φ₀ φ y lam δ xStar γStar)
    {x : Fin (nI + 1) → ℝ} (hx : firstColA0 φ₀ φ ⬝ᵥ x = δ) :
    quadProgramObj φ₀ φ y lam x - quadProgramObj φ₀ φ y lam xStar =
      (x - xStar) ⬝ᵥ (quadMatrixQ φ₀ φ lam).mulVec (x - xStar) := by
  rw [quadProgramObj_sub_eq]
  have hstat :
      (quadMatrixQ φ₀ φ lam).mulVec xStar - (subMatrixA φ₀ φ)ᵀ.mulVec y =
        -(γStar • firstColA0 φ₀ φ) := by rw [← hkkt.1, sub_add_cancel_left]
  have hnull : (x - xStar) ⬝ᵥ firstColA0 φ₀ φ = 0 := by
    rw [dotProduct_comm, dotProduct_sub, hx, hkkt.2, sub_self]
  rw [hstat, dotProduct_neg, dotProduct_smul, smul_eq_mul, hnull]
  ring

/-- Sufficiency of KKT without linear independence: for `0 ≤ lam`, if `(xStar, γStar)` satisfies
`SatisfiesKKT φ₀ φ y lam δ xStar γStar`, then `xStar` is a global minimizer of `quadProgramObj`
over `{x | a₀ᵀ x = δ}`. -/
theorem isMinOn_quadProgramObj_of_satisfiesKKT {φ₀ : H} {φ : Fin nI → H} {y : Fin nI → ℝ}
    {lam δ : ℝ} (hlam : 0 ≤ lam) {xStar : Fin (nI + 1) → ℝ} {γStar : ℝ}
    (hkkt : SatisfiesKKT φ₀ φ y lam δ xStar γStar) :
    IsMinOn (quadProgramObj φ₀ φ y lam) {x | firstColA0 φ₀ φ ⬝ᵥ x = δ} xStar := by
  rw [isMinOn_iff]
  intro x hx
  have hdiff := quadProgramObj_sub_of_satisfiesKKT hkkt hx
  rw [self_dotProduct_quadMatrixQ_mulVec] at hdiff
  have hloss_nonneg : 0 ≤ empiricalLossSq ((subMatrixA φ₀ φ).mulVec (x - xStar)) 0 :=
    empiricalLossSq_nonneg _ _
  have hreg_nonneg : 0 ≤ lam * ‖paramExpansion φ₀ φ (x - xStar)‖ ^ 2 :=
    mul_nonneg hlam (sq_nonneg _)
  linarith

private lemma eq_zero_of_quad_nonneg_forall {q b : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t ^ 2 * q + 2 * t * b) : b = 0 := by
  have hd : 0 < |q| + 1 := by positivity
  have ht := h (-b / (|q| + 1))
  have hmul := mul_le_mul_of_nonneg_left ht (sq_nonneg (|q| + 1))
  have hsimp :
      (|q| + 1) ^ 2 * ((-b / (|q| + 1)) ^ 2 * q + 2 * (-b / (|q| + 1)) * b) =
        b ^ 2 * (q - 2 * |q| - 2) := by
    field_simp
    ring
  rw [mul_zero, hsimp] at hmul
  have hle : q - 2 * |q| - 2 ≤ -2 := by linarith [le_abs_self q, abs_nonneg q]
  have hsq_nonpos : b ^ 2 ≤ 0 := by nlinarith [sq_nonneg b]
  exact sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg b))

private lemma dotProduct_self_pos_of_ne_zero {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have hj_pos : 0 < v j * v j := mul_self_pos.mpr hj
  have hle : v j * v j ≤ ∑ i : Fin m, v i * v i :=
    Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ j)
  exact lt_of_lt_of_le hj_pos hle

private lemma eq_zero_of_dotProduct_self_eq_zero {m : ℕ} {v : Fin m → ℝ} (h : v ⬝ᵥ v = 0) :
    v = 0 := by
  by_contra hv
  exact ne_of_gt (dotProduct_self_pos_of_ne_zero hv) h

/-- Necessity of KKT without linear independence: whenever `a₀ = firstColA0 φ₀ φ ≠ 0` (in
particular whenever `φ₀ ≠ 0`) and `xStar` satisfies `a₀ᵀ xStar = δ` and minimizes
`quadProgramObj φ₀ φ y lam` on `{x | a₀ᵀ x = δ}`, there exists a Lagrange multiplier `γStar ∈ ℝ`
such that `(xStar, γStar)` satisfies `SatisfiesKKT φ₀ φ y lam δ xStar γStar`. -/
theorem exists_satisfiesKKT_of_isMinOn_quadProgramObj {φ₀ : H} {φ : Fin nI → H}
    {y : Fin nI → ℝ} {lam δ : ℝ} (ha₀ : firstColA0 φ₀ φ ≠ 0)
    {xStar : Fin (nI + 1) → ℝ} (hfeas : firstColA0 φ₀ φ ⬝ᵥ xStar = δ)
    (hmin : IsMinOn (quadProgramObj φ₀ φ y lam) {x | firstColA0 φ₀ φ ⬝ᵥ x = δ} xStar) :
    ∃ γStar : ℝ, SatisfiesKKT φ₀ φ y lam δ xStar γStar := by
  set a₀ := firstColA0 φ₀ φ
  set r := (quadMatrixQ φ₀ φ lam).mulVec xStar - (subMatrixA φ₀ φ)ᵀ.mulVec y
  have ha₀_pos : 0 < a₀ ⬝ᵥ a₀ := dotProduct_self_pos_of_ne_zero ha₀
  have ha₀_ne : a₀ ⬝ᵥ a₀ ≠ 0 := ne_of_gt ha₀_pos
  have horth : ∀ d : Fin (nI + 1) → ℝ, a₀ ⬝ᵥ d = 0 → d ⬝ᵥ r = 0 := by
    intro d hd
    refine eq_zero_of_quad_nonneg_forall (q := d ⬝ᵥ (quadMatrixQ φ₀ φ lam).mulVec d) fun t ↦ ?_
    have hxt_feas : a₀ ⬝ᵥ (xStar + t • d) = δ := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hfeas, hd, mul_zero, add_zero]
    have hle : quadProgramObj φ₀ φ y lam xStar ≤ quadProgramObj φ₀ φ y lam (xStar + t • d) :=
      hmin hxt_feas
    have hsub := quadProgramObj_sub_eq φ₀ φ y lam (xStar + t • d) xStar
    rw [add_sub_cancel_left, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hsub
    change 0 ≤ t ^ 2 * (d ⬝ᵥ (quadMatrixQ φ₀ φ lam).mulVec d) + 2 * t * (d ⬝ᵥ r)
    linarith
  refine ⟨-(r ⬝ᵥ a₀) / (a₀ ⬝ᵥ a₀), ?_, hfeas⟩
  set γStar : ℝ := -(r ⬝ᵥ a₀) / (a₀ ⬝ᵥ a₀)
  have hzero_vec : r + γStar • a₀ = 0 := by
    refine eq_zero_of_dotProduct_self_eq_zero ?_
    set z := r + γStar • a₀
    have hd : a₀ ⬝ᵥ (z - ((a₀ ⬝ᵥ z) / (a₀ ⬝ᵥ a₀)) • a₀) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ ha₀_ne, sub_self]
    have hdr := horth (z - ((a₀ ⬝ᵥ z) / (a₀ ⬝ᵥ a₀)) • a₀) hd
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul] at hdr
    have hlin : z ⬝ᵥ z = (z ⬝ᵥ r - (a₀ ⬝ᵥ z) / (a₀ ⬝ᵥ a₀) * (a₀ ⬝ᵥ r)) := by
      change z ⬝ᵥ (r + (-(r ⬝ᵥ a₀) / (a₀ ⬝ᵥ a₀)) • a₀) = _
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm z a₀,
        dotProduct_comm r a₀]
      ring
    linarith
  have hstat : (quadMatrixQ φ₀ φ lam).mulVec xStar + γStar • a₀ =
      (subMatrixA φ₀ φ)ᵀ.mulVec y := by
    have h1 : ((quadMatrixQ φ₀ φ lam).mulVec xStar - (subMatrixA φ₀ φ)ᵀ.mulVec y) +
        γStar • a₀ = 0 := hzero_vec
    ext j
    have hj := congrFun h1 j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hj ⊢
    linarith
  exact hstat

/-- Complete KKT optimality characterization without linear independence: when `0 ≤ lam` and
`firstColA0 φ₀ φ ≠ 0`, a vector `xStar` with `a₀ᵀ xStar = δ` minimizes `quadProgramObj φ₀ φ y lam`
on `{x | a₀ᵀ x = δ}` if and only if there exists `γStar ∈ ℝ` satisfying `SatisfiesKKT`. -/
theorem isMinOn_quadProgramObj_iff_exists_satisfiesKKT {φ₀ : H} {φ : Fin nI → H}
    {y : Fin nI → ℝ} {lam δ : ℝ} (hlam : 0 ≤ lam) (ha₀ : firstColA0 φ₀ φ ≠ 0)
    {xStar : Fin (nI + 1) → ℝ} (hfeas : firstColA0 φ₀ φ ⬝ᵥ xStar = δ) :
    IsMinOn (quadProgramObj φ₀ φ y lam) {x | firstColA0 φ₀ φ ⬝ᵥ x = δ} xStar ↔
      ∃ γStar : ℝ, SatisfiesKKT φ₀ φ y lam δ xStar γStar :=
  ⟨exists_satisfiesKKT_of_isMinOn_quadProgramObj ha₀ hfeas,
    fun ⟨_, hkkt⟩ ↦ isMinOn_quadProgramObj_of_satisfiesKKT hlam hkkt⟩

/-- When the augmented representer family `augBasis φ₀ φ` is linearly independent, the parametric
expansion map `paramExpansion φ₀ φ` has trivial kernel (`paramExpansion φ₀ φ x = 0 ↔ x = 0`). -/
theorem paramExpansion_eq_zero_iff_of_linearIndependent {φ₀ : H} {φ : Fin nI → H}
    (hli : LinearIndependent ℝ (augBasis φ₀ φ)) (x : Fin (nI + 1) → ℝ) :
    paramExpansion φ₀ φ x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  ext j
  exact Fintype.linearIndependent_iff.mp hli x hx j

/-- When `φ₀, φ₁, …, φ_{n_I}` are linearly independent (`LinearIndependent ℝ (augBasis φ₀ φ)`), the
Gram matrix `Φ = gramMatrixPhi φ₀ φ` is positive definite, by
`Matrix.posDef_gram_iff_linearIndependent`. -/
theorem posDef_gramMatrixPhi {φ₀ : H} {φ : Fin nI → H}
    (hli : LinearIndependent ℝ (augBasis φ₀ φ)) :
    (gramMatrixPhi φ₀ φ).PosDef :=
  Matrix.posDef_gram_iff_linearIndependent.mpr hli

/-- When `φ₀, φ₁, …, φ_{n_I}` are linearly independent and `0 < lam`, the quadratic program matrix
`Q = Aᵀ A + λ Φ` is positive definite. -/
theorem posDef_quadMatrixQ {φ₀ : H} {φ : Fin nI → H} {lam : ℝ}
    (hli : LinearIndependent ℝ (augBasis φ₀ φ)) (hlam : 0 < lam) :
    (quadMatrixQ φ₀ φ lam).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_quadMatrixQ φ₀ φ lam) fun d hd ↦ ?_
  change 0 < d ⬝ᵥ (quadMatrixQ φ₀ φ lam).mulVec d
  rw [self_dotProduct_quadMatrixQ_mulVec]
  have h1 : 0 ≤ empiricalLossSq ((subMatrixA φ₀ φ).mulVec d) 0 := empiricalLossSq_nonneg _ _
  have hne : paramExpansion φ₀ φ d ≠ 0 :=
    mt (paramExpansion_eq_zero_iff_of_linearIndependent hli d).mp hd
  have hnorm_ne : ‖paramExpansion φ₀ φ d‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have h2 : 0 < lam * ‖paramExpansion φ₀ φ d‖ ^ 2 := by positivity
  linarith

/-- When `augBasis φ₀ φ` is linearly independent, the steady-state representer `φ₀` is non-zero. -/
theorem phiZero_ne_zero_of_linearIndependent {φ₀ : H} {φ : Fin nI → H}
    (hli : LinearIndependent ℝ (augBasis φ₀ φ)) :
    φ₀ ≠ 0 := by
  simpa using hli.ne_zero (0 : Fin (nI + 1))

/-- When `augBasis φ₀ φ` is linearly independent, the first column `a₀ = firstColA0 φ₀ φ` of `Φ`
is non-zero. -/
theorem firstColA0_ne_zero_of_linearIndependent {φ₀ : H} {φ : Fin nI → H}
    (hli : LinearIndependent ℝ (augBasis φ₀ φ)) :
    firstColA0 φ₀ φ ≠ 0 :=
  firstColA0_ne_zero_of_phiZero_ne_zero (phiZero_ne_zero_of_linearIndependent hli) φ

/-- When `augBasis φ₀ φ` is linearly independent and `0 < lam`, the denominator `a₀ᵀ Q⁻¹ a₀`
is strictly positive. -/
theorem firstColA0_quadMatrixQ_inv_pos {φ₀ : H} {φ : Fin nI → H} {lam : ℝ}
    (hli : LinearIndependent ℝ (augBasis φ₀ φ)) (hlam : 0 < lam) :
    0 < firstColA0 φ₀ φ ⬝ᵥ (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ) :=
  (posDef_quadMatrixQ hli hlam).inv.dotProduct_mulVec_pos
    (firstColA0_ne_zero_of_linearIndependent hli)

/-- The repaired closed-form optimal primal vector `x⋆ ∈ ℝ^{n_I + 1}` with the final factor
`Q⁻¹ a₀`: `x⋆ = Q⁻¹ Aᵀ y + ((δ - a₀ᵀ Q⁻¹ Aᵀ y) / (a₀ᵀ Q⁻¹ a₀)) Q⁻¹ a₀`. -/
noncomputable def closedFormXStar (φ₀ : H) (φ : Fin nI → H) (y : Fin nI → ℝ)
    (lam δ : ℝ) : Fin (nI + 1) → ℝ :=
  (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec y) +
    ((δ - firstColA0 φ₀ φ ⬝ᵥ
        (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec y)) /
      (firstColA0 φ₀ φ ⬝ᵥ (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ))) •
      (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ)

/-- Definitional expansion of `closedFormXStar`. -/
theorem closedFormXStar_def (φ₀ : H) (φ : Fin nI → H) (y : Fin nI → ℝ) (lam δ : ℝ) :
    closedFormXStar φ₀ φ y lam δ =
      (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec y) +
        ((δ - firstColA0 φ₀ φ ⬝ᵥ
            (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec y)) /
          (firstColA0 φ₀ φ ⬝ᵥ (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ))) •
          (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ) := by rfl

/-- The closed-form optimal Lagrange multiplier `γ⋆ = (a₀ᵀ Q⁻¹ Aᵀ y - δ) / (a₀ᵀ Q⁻¹ a₀) ∈ ℝ`. -/
noncomputable def closedFormGammaStar (φ₀ : H) (φ : Fin nI → H) (y : Fin nI → ℝ)
    (lam δ : ℝ) : ℝ :=
  (firstColA0 φ₀ φ ⬝ᵥ
      (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec y) - δ) /
    (firstColA0 φ₀ φ ⬝ᵥ (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ))

/-- Definitional expansion of `closedFormGammaStar`. -/
theorem closedFormGammaStar_def (φ₀ : H) (φ : Fin nI → H) (y : Fin nI → ℝ) (lam δ : ℝ) :
    closedFormGammaStar φ₀ φ y lam δ =
      (firstColA0 φ₀ φ ⬝ᵥ
          (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec y) - δ) /
        (firstColA0 φ₀ φ ⬝ᵥ (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ)) := by rfl

private lemma quadMatrixQ_mulVec_inv_mulVec {φ₀ : H} {φ : Fin nI → H} {lam : ℝ}
    (hli : LinearIndependent ℝ (augBasis φ₀ φ)) (hlam : 0 < lam)
    (v : Fin (nI + 1) → ℝ) :
    (quadMatrixQ φ₀ φ lam).mulVec ((quadMatrixQ φ₀ φ lam)⁻¹.mulVec v) = v := by
  have hdet : IsUnit (quadMatrixQ φ₀ φ lam).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp (posDef_quadMatrixQ hli hlam).isUnit
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma quadMatrixQ_inv_mulVec_mulVec {φ₀ : H} {φ : Fin nI → H} {lam : ℝ}
    (hli : LinearIndependent ℝ (augBasis φ₀ φ)) (hlam : 0 < lam)
    (v : Fin (nI + 1) → ℝ) :
    (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((quadMatrixQ φ₀ φ lam).mulVec v) = v := by
  have hdet : IsUnit (quadMatrixQ φ₀ φ lam).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp (posDef_quadMatrixQ hli hlam).isUnit
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- When `augBasis φ₀ φ` is linearly independent and `0 < lam`, the repaired closed-form pair
`(closedFormXStar φ₀ φ y lam δ, closedFormGammaStar φ₀ φ y lam δ)` satisfies `SatisfiesKKT`. -/
theorem satisfiesKKT_closedForm {φ₀ : H} {φ : Fin nI → H} (y : Fin nI → ℝ)
    {lam : ℝ} (δ : ℝ) (hli : LinearIndependent ℝ (augBasis φ₀ φ)) (hlam : 0 < lam) :
    SatisfiesKKT φ₀ φ y lam δ
      (closedFormXStar φ₀ φ y lam δ) (closedFormGammaStar φ₀ φ y lam δ) := by
  have hdenom_ne :
      firstColA0 φ₀ φ ⬝ᵥ (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ) ≠ 0 :=
    ne_of_gt (firstColA0_quadMatrixQ_inv_pos hli hlam)
  refine ⟨?_, ?_⟩
  · rw [closedFormXStar, closedFormGammaStar, Matrix.mulVec_add, Matrix.mulVec_smul,
      quadMatrixQ_mulVec_inv_mulVec hli hlam, quadMatrixQ_mulVec_inv_mulVec hli hlam,
      add_assoc, ← add_smul]
    have hcoeff :
        (δ - firstColA0 φ₀ φ ⬝ᵥ
            (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec y)) /
          (firstColA0 φ₀ φ ⬝ᵥ (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ)) +
        (firstColA0 φ₀ φ ⬝ᵥ
            (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec y) - δ) /
          (firstColA0 φ₀ φ ⬝ᵥ (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ)) = 0 := by ring
    rw [hcoeff, zero_smul, add_zero]
  · rw [closedFormXStar, dotProduct_add, dotProduct_smul, smul_eq_mul,
      div_mul_cancel₀ _ hdenom_ne, add_sub_cancel]

/-- When `augBasis φ₀ φ` is linearly independent and `0 < lam`, a pair `(x, γ)` satisfies the KKT
linear system `SatisfiesKKT φ₀ φ y lam δ x γ` if and only if `x = closedFormXStar φ₀ φ y lam δ`
and `γ = closedFormGammaStar φ₀ φ y lam δ`. -/
theorem satisfiesKKT_iff_eq_closedForm {φ₀ : H} {φ : Fin nI → H} (y : Fin nI → ℝ)
    {lam : ℝ} (δ : ℝ) (hli : LinearIndependent ℝ (augBasis φ₀ φ)) (hlam : 0 < lam)
    (x : Fin (nI + 1) → ℝ) (γ : ℝ) :
    SatisfiesKKT φ₀ φ y lam δ x γ ↔
      x = closedFormXStar φ₀ φ y lam δ ∧ γ = closedFormGammaStar φ₀ φ y lam δ := by
  refine ⟨fun hkkt ↦ ?_, fun ⟨hx, hγ⟩ ↦ by
    rw [hx, hγ]
    exact satisfiesKKT_closedForm y δ hli hlam⟩
  have hdenom_ne :
      firstColA0 φ₀ φ ⬝ᵥ (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ) ≠ 0 :=
    ne_of_gt (firstColA0_quadMatrixQ_inv_pos hli hlam)
  have hx_rel :
      x + γ • (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ) =
        (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec y) := by
    have hinv := congrArg (quadMatrixQ φ₀ φ lam)⁻¹.mulVec hkkt.1
    rwa [Matrix.mulVec_add, Matrix.mulVec_smul,
      quadMatrixQ_inv_mulVec_mulVec hli hlam] at hinv
  have hγ_eq : γ = closedFormGammaStar φ₀ φ y lam δ := by
    have hdot := congrArg (firstColA0 φ₀ φ ⬝ᵥ ·) hx_rel
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hkkt.2] at hdot
    rw [closedFormGammaStar, eq_div_iff hdenom_ne]
    linarith
  have hx_eq : x = closedFormXStar φ₀ φ y lam δ := by
    have hx_sub :
        x = (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec y) -
          γ • (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ) :=
      eq_sub_of_add_eq hx_rel
    rw [hx_sub, hγ_eq, closedFormXStar, closedFormGammaStar, sub_eq_add_neg, ← neg_smul]
    congr 2; ring
  exact ⟨hx_eq, hγ_eq⟩

/-- When `augBasis φ₀ φ` is linearly independent and `0 < lam`, `closedFormXStar φ₀ φ y lam δ`
satisfies the steady-state constraint `a₀ᵀ x⋆ = δ`, minimizes `quadProgramObj φ₀ φ y lam` on
`{x | a₀ᵀ x = δ}`, and every feasible `x ≠ closedFormXStar φ₀ φ y lam δ` has strictly larger
objective value. -/
theorem isMinOn_quadProgramObj_closedFormXStar {φ₀ : H} {φ : Fin nI → H} (y : Fin nI → ℝ)
    {lam : ℝ} (δ : ℝ) (hli : LinearIndependent ℝ (augBasis φ₀ φ)) (hlam : 0 < lam) :
    firstColA0 φ₀ φ ⬝ᵥ closedFormXStar φ₀ φ y lam δ = δ ∧
      IsMinOn (quadProgramObj φ₀ φ y lam) {x | firstColA0 φ₀ φ ⬝ᵥ x = δ}
        (closedFormXStar φ₀ φ y lam δ) ∧
      ∀ x : Fin (nI + 1) → ℝ, firstColA0 φ₀ φ ⬝ᵥ x = δ →
        x ≠ closedFormXStar φ₀ φ y lam δ →
        quadProgramObj φ₀ φ y lam (closedFormXStar φ₀ φ y lam δ) <
          quadProgramObj φ₀ φ y lam x := by
  have hkkt := satisfiesKKT_closedForm y δ hli hlam
  refine ⟨hkkt.2, isMinOn_quadProgramObj_of_satisfiesKKT (le_of_lt hlam) hkkt, ?_⟩
  intro x hx hne
  have hdiff := quadProgramObj_sub_of_satisfiesKKT hkkt hx
  have hpos :
      0 < (x - closedFormXStar φ₀ φ y lam δ) ⬝ᵥ
        (quadMatrixQ φ₀ φ lam).mulVec (x - closedFormXStar φ₀ φ y lam δ) :=
    (posDef_quadMatrixQ hli hlam).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- The printed formula `x_printed = Q⁻¹ Aᵀ y + ((δ - a₀ᵀ Q⁻¹ Aᵀ y) / (a₀ᵀ Q⁻¹ a₀)) Q a₀`,
which has `Q a₀` in place of `Q⁻¹ a₀` in the final term. -/
noncomputable def printedEq35XStar (φ₀ : H) (φ : Fin nI → H) (y : Fin nI → ℝ)
    (lam δ : ℝ) : Fin (nI + 1) → ℝ :=
  (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec y) +
    ((δ - firstColA0 φ₀ φ ⬝ᵥ
        (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec y)) /
      (firstColA0 φ₀ φ ⬝ᵥ (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ))) •
      (quadMatrixQ φ₀ φ lam).mulVec (firstColA0 φ₀ φ)

/-- Definitional expansion of `printedEq35XStar`. -/
theorem printedEq35XStar_def (φ₀ : H) (φ : Fin nI → H) (y : Fin nI → ℝ) (lam δ : ℝ) :
    printedEq35XStar φ₀ φ y lam δ =
      (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec y) +
        ((δ - firstColA0 φ₀ φ ⬝ᵥ
            (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec y)) /
          (firstColA0 φ₀ φ ⬝ᵥ (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ))) •
          (quadMatrixQ φ₀ φ lam).mulVec (firstColA0 φ₀ φ) := by rfl

/-- When `augBasis φ₀ φ` is linearly independent and `0 < lam`, the printed formula
`printedEq35XStar φ₀ φ y lam δ` violates the steady-state equality constraint `a₀ᵀ x = δ` whenever
`δ ≠ a₀ᵀ Q⁻¹ Aᵀ y` and `a₀ᵀ Q a₀ ≠ a₀ᵀ Q⁻¹ a₀`. -/
theorem firstColA0_dot_printedEq35XStar_ne {φ₀ : H} {φ : Fin nI → H} (y : Fin nI → ℝ)
    {lam δ : ℝ} (hli : LinearIndependent ℝ (augBasis φ₀ φ)) (hlam : 0 < lam)
    (hδ : δ ≠ firstColA0 φ₀ φ ⬝ᵥ
      (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec y))
    (hQ : firstColA0 φ₀ φ ⬝ᵥ (quadMatrixQ φ₀ φ lam).mulVec (firstColA0 φ₀ φ) ≠
      firstColA0 φ₀ φ ⬝ᵥ (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ)) :
    firstColA0 φ₀ φ ⬝ᵥ printedEq35XStar φ₀ φ y lam δ ≠ δ := by
  have hdenom_ne :
      firstColA0 φ₀ φ ⬝ᵥ (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ) ≠ 0 :=
    ne_of_gt (firstColA0_quadMatrixQ_inv_pos hli hlam)
  rw [printedEq35XStar, dotProduct_add, dotProduct_smul, smul_eq_mul]
  intro heq
  have hdiv :
      ((δ - firstColA0 φ₀ φ ⬝ᵥ
          (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec y)) /
        (firstColA0 φ₀ φ ⬝ᵥ (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ))) *
        (firstColA0 φ₀ φ ⬝ᵥ (quadMatrixQ φ₀ φ lam).mulVec (firstColA0 φ₀ φ)) =
      δ - firstColA0 φ₀ φ ⬝ᵥ
        (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec y) := by linarith
  have hnum_ne :
      δ - firstColA0 φ₀ φ ⬝ᵥ
        (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec y) ≠ 0 :=
    sub_ne_zero.mpr hδ
  have hmul :
      (δ - firstColA0 φ₀ φ ⬝ᵥ
        (quadMatrixQ φ₀ φ lam)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec y)) *
        (firstColA0 φ₀ φ ⬝ᵥ (quadMatrixQ φ₀ φ lam).mulVec (firstColA0 φ₀ φ) -
          firstColA0 φ₀ φ ⬝ᵥ (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ)) = 0 := by
    have h1 := congrArg
      (· * (firstColA0 φ₀ φ ⬝ᵥ (quadMatrixQ φ₀ φ lam)⁻¹.mulVec (firstColA0 φ₀ φ))) hdiv
    rw [mul_right_comm, div_mul_cancel₀ _ hdenom_ne] at h1
    linarith
  rcases mul_eq_zero.mp hmul with h0 | h0
  · exact hnum_ne h0
  · exact hQ (sub_eq_zero.mp h0)

end QuadraticProgramKKT

/-! ### Section 3: Cross-Validation Metric and R-Squared Fit Metric -/

section EvaluationMetrics

/-- The cross-validation prediction error metric
`v(θ) = (1 / |ℐ_V|) ∑_{i ∈ ℐ_V} (y_{t_i} - L_{t_i}^u(g))²`. -/
noncomputable def validationMetric {nD : ℕ} (IV : Finset (Fin nD))
    (y pred : Fin nD → ℝ) : ℝ :=
  (1 / (IV.card : ℝ)) * ∑ i ∈ IV, (y i - pred i) ^ 2

/-- Definitional expansion of `validationMetric`. -/
theorem validationMetric_def {nD : ℕ} (IV : Finset (Fin nD)) (y pred : Fin nD → ℝ) :
    validationMetric IV y pred =
      (1 / (IV.card : ℝ)) * ∑ i ∈ IV, (y i - pred i) ^ 2 := by rfl

/-- The cross-validation prediction error metric `validationMetric IV y pred` is non-negative. -/
theorem validationMetric_nonneg {nD : ℕ} (IV : Finset (Fin nD)) (y pred : Fin nD → ℝ) :
    0 ≤ validationMetric IV y pred := by
  unfold validationMetric
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- When the predicted outputs match the measured outputs (`pred = y`), `validationMetric`
vanishes. -/
@[simp, grind =]
theorem validationMetric_self {nD : ℕ} (IV : Finset (Fin nD)) (y : Fin nD → ℝ) :
    validationMetric IV y y = 0 := by
  simp [validationMetric]

/-- The R-squared / coefficient of determination fit metric
`fit(g) = 100 * (1 - ‖g - g_S‖ / ‖g_S‖)`. -/
noncomputable def fitMetric {E : Type*} [SeminormedAddCommGroup E] (gS g : E) : ℝ :=
  100 * (1 - ‖g - gS‖ / ‖gS‖)

/-- Definitional expansion of `fitMetric`. -/
theorem fitMetric_def {E : Type*} [SeminormedAddCommGroup E] (gS g : E) :
    fitMetric gS g = 100 * (1 - ‖g - gS‖ / ‖gS‖) := by rfl

/-- Evaluating `fitMetric` at the true impulse response `g = gS` yields `100` (`100%`). -/
@[simp, grind =]
theorem fitMetric_self {E : Type*} [SeminormedAddCommGroup E] (gS : E) :
    fitMetric gS gS = 100 := by
  simp [fitMetric]

/-- The R-squared fit metric never exceeds `100`: `fitMetric gS g ≤ 100`. -/
theorem fitMetric_le_hundred {E : Type*} [SeminormedAddCommGroup E] (gS g : E) :
    fitMetric gS g ≤ 100 := by
  unfold fitMetric
  have hdiv : 0 ≤ ‖g - gS‖ / ‖gS‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
  linarith

/-- On a normed group `E`, for a non-zero true system `gS ≠ 0`, `fitMetric gS g = 100` if and only
if `g = gS`. -/
theorem fitMetric_eq_hundred_iff {E : Type*} [NormedAddCommGroup E] {gS : E}
    (hgS : gS ≠ 0) (g : E) :
    fitMetric gS g = 100 ↔ g = gS := by
  have hnorm_ne : ‖gS‖ ≠ 0 := norm_ne_zero_iff.mpr hgS
  unfold fitMetric
  constructor
  · intro h
    have hdiv : ‖g - gS‖ / ‖gS‖ = 0 := by linarith
    have hnum : ‖g - gS‖ = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hnorm_ne
    exact sub_eq_zero.mp (norm_eq_zero.mp hnum)
  · rintro rfl
    simp

end EvaluationMetrics

end Papers.arxiv_2111_00409
