module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samah Karim, Edgar Solomonik, "Efficient
   Preconditioners for Interior Point Methods via a New Schur Complement-Based Strategy",
   arXiv:2104.12916, https://arxiv.org/abs/2104.12916, DOI: https://doi.org/10.1137/21m1416552.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Equality-and-Inequality Constrained Convex Quadratic Programming and KKT Optimality

Formalization of the constrained convex quadratic programming formulation, simple/box bound
specializations, primal regularization, Lagrangian Fréchet derivative, and KKT global optimality
theory from Sections 1, 2, and 6 of:

> Samah Karim and Edgar Solomonik,
> *Efficient Preconditioners for Interior Point Methods via a New Schur Complement-Based Strategy*,
> `arXiv:2104.12916`, *SIAM Journal on Matrix Analysis and Applications* (2022), under standard
> Lean axioms.

We formalize the equality-and-inequality constrained convex quadratic program
$$\min_{x \in \mathbb{R}^n} \tfrac{1}{2} x^\top H x + x^\top c
\qquad \text{subject to} \qquad A x = b, \quad C x \ge d,$$
over finite index types `n`, `m₁`, `m₂`, bridged directly to the shared quadratic-program carrier
`Optimization.qpObj` / `Optimization.IsQPFeasible` / `Optimization.IsQPPrimalOpt` /
`Optimization.IsQPKKT` from `PaperLib.Optimization.NonlinearProgramming.QuadraticProgram`:

1. **QP objective, feasibility, global optimality, and simple/box bounds**: `qpGenObj`,
   `qpGenObj_eq_qpObj`, `IsQPGenFeasible`, `IsQPGenOptimal`, existence and uniqueness under
   `H.PosDef` (`existsUnique_isQPGenOptimal_of_posDef`), and full column rank (`Function.Injective
   C.mulVec`) for simple bounds $C = I$ (`injective_one_mulVec`) and two-sided box bounds
   $C = [I\;\;-I]^\top$ (`boxBoundMatrix`, `boxBoundRhs`, `boxBound_le_mulVec_iff`,
   `injective_boxBoundMatrix_mulVec`).
2. **Lagrangian Fréchet derivative and KKT optimality**: `qpLagrangian`, Fréchet differentiability
   `hasFDerivAt_qpLagrangian` with gradient $H x + c - A^\top \lambda - C^\top \nu$, original and
   slack-variable KKT conditions `IsQPGenKKT` and `IsQPGenSlackKKT`, exact equivalence
   `isQPGenKKT_iff_exists_isQPGenSlackKKT`, necessary-and-sufficient KKT global optimality
   (`isQPGenOptimal_of_isQPGenKKT`, `exists_isQPGenKKT_of_isQPGenOptimal`,
   `isQPGenOptimal_iff_exists_isQPGenKKT`), and primal regularization `H + ρ • 1`
   (`posDef_add_smul_one_of_posSemidef`).
3. **Non-tautology witnesses**: explicit `Fin 2` witnesses failing `IsQPGenFeasible` and
   `IsQPGenKKT`.

## Main declarations

- `Papers.arxiv_2104_12916.qpGenObj`, `Papers.arxiv_2104_12916.qpGenObj_eq_qpObj`,
  `Papers.arxiv_2104_12916.IsQPGenFeasible`, `Papers.arxiv_2104_12916.IsQPGenOptimal`,
  `Papers.arxiv_2104_12916.existsUnique_isQPGenOptimal_of_posDef`.
- `Papers.arxiv_2104_12916.injective_one_mulVec`,
  `Papers.arxiv_2104_12916.boxBoundMatrix`, `Papers.arxiv_2104_12916.boxBoundRhs`,
  `Papers.arxiv_2104_12916.boxBound_le_mulVec_iff`,
  `Papers.arxiv_2104_12916.injective_boxBoundMatrix_mulVec`.
- `Papers.arxiv_2104_12916.qpLagrangian`, `Papers.arxiv_2104_12916.hasFDerivAt_qpLagrangian`,
  `Papers.arxiv_2104_12916.IsQPGenKKT`, `Papers.arxiv_2104_12916.IsQPGenSlackKKT`,
  `Papers.arxiv_2104_12916.dotProduct_eq_zero_iff_forall_mul_eq_zero`,
  `Papers.arxiv_2104_12916.isQPGenKKT_iff_exists_isQPGenSlackKKT`,
  `Papers.arxiv_2104_12916.isQPGenOptimal_of_isQPGenKKT`,
  `Papers.arxiv_2104_12916.exists_isQPGenKKT_of_isQPGenOptimal`,
  `Papers.arxiv_2104_12916.isQPGenOptimal_iff_exists_isQPGenKKT`,
  `Papers.arxiv_2104_12916.posDef_add_smul_one_of_posSemidef`.
- `Papers.arxiv_2104_12916.exists_not_isQPGenFeasible_fin2`,
  `Papers.arxiv_2104_12916.exists_not_isQPGenKKT_fin2`.

## Source correspondence

Corresponds to `arXiv:2104.12916`:
- `introduction.tex`: `` (`qpGenObj`, `IsQPGenFeasible`, `IsQPGenOptimal`,
  `existsUnique_isQPGenOptimal_of_posDef`), simple and box bound encodings (`injective_one_mulVec`,
  `boxBoundMatrix`, `boxBoundRhs`, `boxBound_le_mulVec_iff`, `injective_boxBoundMatrix_mulVec`).
- `quadratic-program.tex`: `` (`qpLagrangian`, `hasFDerivAt_qpLagrangian`),
  KKT conditions and slack reformulation ``, ``,
  ``, `` (`IsQPGenKKT`, `IsQPGenSlackKKT`,
  `dotProduct_eq_zero_iff_forall_mul_eq_zero`, `isQPGenKKT_iff_exists_isQPGenSlackKKT`,
  `isQPGenOptimal_of_isQPGenKKT`, `exists_isQPGenKKT_of_isQPGenOptimal`,
  `isQPGenOptimal_iff_exists_isQPGenKKT`).
- `results.tex`: primal regularization `H + ρ I` (`posDef_add_smul_one_of_posSemidef`).

## Formalization Notes

None in the sections formalized in this module.
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2104_12916

/-! ### 1. General Convex QP, Simple/Box Bounds, Lagrangian, and KKT Optimality -/

section QPFormulation

variable {n m₁ m₂ : Type*} [Fintype n]

/-- Quadratic objective `(1 / 2) * (x ⬝ᵥ (H *ᵥ x)) + x ⬝ᵥ c` for a general convex QP. -/
noncomputable def qpGenObj (H : Matrix n n ℝ) (c x : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (H *ᵥ x)) + x ⬝ᵥ c

/-- Definitional unfolding of `qpGenObj`. -/
theorem qpGenObj_def (H : Matrix n n ℝ) (c x : n → ℝ) :
    qpGenObj H c x = (1 / 2 : ℝ) * (x ⬝ᵥ (H *ᵥ x)) + x ⬝ᵥ c := by rfl

@[simp, grind =] lemma qpGenObj_zero (H : Matrix n n ℝ) (c : n → ℝ) : qpGenObj H c 0 = 0 := by
  simp [qpGenObj_def]

@[simp, grind =] lemma qpGenObj_zero_hessian (c x : n → ℝ) :
    qpGenObj (0 : Matrix n n ℝ) c x = x ⬝ᵥ c := by simp [qpGenObj_def]

@[simp, grind =] lemma qpGenObj_zero_linear (H : Matrix n n ℝ) (x : n → ℝ) :
    qpGenObj H 0 x = (1 / 2 : ℝ) * (x ⬝ᵥ (H *ᵥ x)) := by simp [qpGenObj_def]

/-- Bridge between `qpGenObj` and `Optimization.qpObj`: both represent the same quadratic
objective. -/
theorem qpGenObj_eq_qpObj (H : Matrix n n ℝ) (c x : n → ℝ) :
    qpGenObj H c x = Optimization.qpObj H c x := by
  rw [qpGenObj_def, Optimization.qpObj_def, dotProduct_comm x c, add_comm]

/-- Primal feasibility for the equality-and-inequality constrained QP: `A *ᵥ x = b` and
`d i ≤ (C *ᵥ x) i` for all `i`. -/
def IsQPGenFeasible (A : Matrix m₁ n ℝ) (b : m₁ → ℝ) (C : Matrix m₂ n ℝ) (d : m₂ → ℝ)
    (x : n → ℝ) : Prop :=
  A *ᵥ x = b ∧ ∀ i, d i ≤ (C *ᵥ x) i

/-- Definitional unfolding of `IsQPGenFeasible`. -/
theorem isQPGenFeasible_def (A : Matrix m₁ n ℝ) (b : m₁ → ℝ) (C : Matrix m₂ n ℝ) (d : m₂ → ℝ)
    (x : n → ℝ) : IsQPGenFeasible A b C d x = (A *ᵥ x = b ∧ ∀ i, d i ≤ (C *ᵥ x) i) := by rfl

@[simp, grind =] lemma isQPGenFeasible_iff {A : Matrix m₁ n ℝ} {b : m₁ → ℝ}
    {C : Matrix m₂ n ℝ} {d : m₂ → ℝ} {x : n → ℝ} :
    IsQPGenFeasible A b C d x ↔ A *ᵥ x = b ∧ ∀ i, d i ≤ (C *ᵥ x) i := by rfl

/-- Global primal optimality for the equality-and-inequality constrained QP. -/
def IsQPGenOptimal (H : Matrix n n ℝ) (c : n → ℝ) (A : Matrix m₁ n ℝ) (b : m₁ → ℝ)
    (C : Matrix m₂ n ℝ) (d : m₂ → ℝ) (x : n → ℝ) : Prop :=
  IsQPGenFeasible A b C d x ∧ ∀ y, IsQPGenFeasible A b C d y → qpGenObj H c x ≤ qpGenObj H c y

/-- Definitional unfolding of `IsQPGenOptimal`. -/
theorem isQPGenOptimal_def (H : Matrix n n ℝ) (c : n → ℝ) (A : Matrix m₁ n ℝ) (b : m₁ → ℝ)
    (C : Matrix m₂ n ℝ) (d : m₂ → ℝ) (x : n → ℝ) :
    IsQPGenOptimal H c A b C d x =
      (IsQPGenFeasible A b C d x ∧
        ∀ y, IsQPGenFeasible A b C d y → qpGenObj H c x ≤ qpGenObj H c y) := by rfl

@[simp, grind =] lemma isQPGenOptimal_iff {H : Matrix n n ℝ} {c : n → ℝ}
    {A : Matrix m₁ n ℝ} {b : m₁ → ℝ} {C : Matrix m₂ n ℝ} {d : m₂ → ℝ} {x : n → ℝ} :
    IsQPGenOptimal H c A b C d x ↔
      IsQPGenFeasible A b C d x ∧
        ∀ y, IsQPGenFeasible A b C d y → qpGenObj H c x ≤ qpGenObj H c y := by rfl

private def genIneqMatrix (A : Matrix m₁ n ℝ) (C : Matrix m₂ n ℝ) :
    Matrix ((m₁ ⊕ m₁) ⊕ m₂) n ℝ :=
  Matrix.fromRows (Matrix.fromRows A (-A)) (-C)

private def genIneqRhs (b : m₁ → ℝ) (d : m₂ → ℝ) : (m₁ ⊕ m₁) ⊕ m₂ → ℝ :=
  Matrix.vec3 b (-b) (-d)

private lemma isQPGenFeasible_iff_isQPFeasible (A : Matrix m₁ n ℝ) (b : m₁ → ℝ)
    (C : Matrix m₂ n ℝ) (d : m₂ → ℝ) (x : n → ℝ) :
    IsQPGenFeasible A b C d x ↔
      Optimization.IsQPFeasible (genIneqMatrix A C) (genIneqRhs b d) x := by
  rw [isQPGenFeasible_iff, Optimization.isQPFeasible_iff]
  have hmul : genIneqMatrix A C *ᵥ x = Matrix.vec3 (A *ᵥ x) (-(A *ᵥ x)) (-(C *ᵥ x)) := by
    rw [genIneqMatrix, Matrix.fromRows_mulVec, Matrix.fromRows_mulVec, Matrix.neg_mulVec,
      Matrix.neg_mulVec, Matrix.vec3_def]
  rw [hmul, genIneqRhs]
  constructor
  · rintro ⟨heq, hineq⟩ ((i | i) | j)
    · simp [heq]
    · simp [heq]
    · simpa using neg_le_neg (hineq j)
  · intro h
    refine ⟨funext fun i ↦ le_antisymm ?_ ?_, fun j ↦ ?_⟩
    · simpa using h (Sum.inl (Sum.inl i))
    · have h2 := h (Sum.inl (Sum.inr i))
      simp only [Matrix.vec3_inl_inr, Pi.neg_apply, neg_le_neg_iff] at h2
      exact h2
    · have h3 := h (Sum.inr j)
      simp only [Matrix.vec3_inr, Pi.neg_apply, neg_le_neg_iff] at h3
      exact h3

private lemma isQPGenOptimal_iff_isQPPrimalOpt (H : Matrix n n ℝ) (c : n → ℝ)
    (A : Matrix m₁ n ℝ) (b : m₁ → ℝ) (C : Matrix m₂ n ℝ) (d : m₂ → ℝ) (x : n → ℝ) :
    IsQPGenOptimal H c A b C d x ↔
      Optimization.IsQPPrimalOpt H c (genIneqMatrix A C) (genIneqRhs b d) x := by
  rw [isQPGenOptimal_iff, Optimization.isQPPrimalOpt_iff, isQPGenFeasible_iff_isQPFeasible]
  refine and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
  rw [isQPGenFeasible_iff_isQPFeasible, qpGenObj_eq_qpObj, qpGenObj_eq_qpObj]

/-- Existence and uniqueness of the global minimizer for a strictly convex QP (`H.PosDef`) with a
nonempty feasible set. -/
theorem existsUnique_isQPGenOptimal_of_posDef {H : Matrix n n ℝ} (hH : H.PosDef) (c : n → ℝ)
    (A : Matrix m₁ n ℝ) (b : m₁ → ℝ) (C : Matrix m₂ n ℝ) (d : m₂ → ℝ)
    (hfeas : ∃ x₀ : n → ℝ, IsQPGenFeasible A b C d x₀) :
    ∃! x : n → ℝ, IsQPGenOptimal H c A b C d x := by
  have hfeas' : ∃ x₀ : n → ℝ, Optimization.IsQPFeasible (genIneqMatrix A C) (genIneqRhs b d) x₀ :=
    let ⟨x₀, hx₀⟩ := hfeas
    ⟨x₀, (isQPGenFeasible_iff_isQPFeasible A b C d x₀).mp hx₀⟩
  obtain ⟨x, hx, huniq⟩ := Optimization.existsUnique_isQPPrimalOpt_of_posDef hH c
    (genIneqMatrix A C) (genIneqRhs b d) hfeas'
  exact ⟨x, (isQPGenOptimal_iff_isQPPrimalOpt H c A b C d x).mpr hx,
    fun y hy ↦ huniq y ((isQPGenOptimal_iff_isQPPrimalOpt H c A b C d y).mp hy)⟩

/-- Simple-bound inequality matrix `C = 1` (`x ≥ d`) has full column rank (`mulVec` injective). -/
theorem injective_one_mulVec [DecidableEq n] :
    Function.Injective (1 : Matrix n n ℝ).mulVec := fun x₁ x₂ h ↦ by
  simpa only [one_mulVec] using h

/-- Two-sided box-bound inequality matrix `C = [I; -I] : Matrix (n ⊕ n) n ℝ` encoding `l ≤ x ≤ u`
as `C *ᵥ x ≥ Sum.elim l (-u)`. -/
def boxBoundMatrix (n : Type*) [DecidableEq n] : Matrix (n ⊕ n) n ℝ :=
  Matrix.fromRows 1 (-1)

/-- Definitional unfolding of `boxBoundMatrix`. -/
theorem boxBoundMatrix_def (n : Type*) [DecidableEq n] :
    boxBoundMatrix n = Matrix.fromRows 1 (-1) := by rfl

/-- Right-hand side `Sum.elim l (-u)` for two-sided box bounds `l ≤ x ≤ u`. -/
def boxBoundRhs {n : Type*} (l u : n → ℝ) : n ⊕ n → ℝ :=
  Sum.elim l (-u)

/-- Definitional unfolding of `boxBoundRhs`. -/
theorem boxBoundRhs_def {n : Type*} (l u : n → ℝ) :
    boxBoundRhs l u = Sum.elim l (-u) := by rfl

/-- Exact encoding of two-sided box bounds `l ≤ x ≤ u` as `boxBoundMatrix n *ᵥ x ≥ boxBoundRhs l u`.
-/
theorem boxBound_le_mulVec_iff [DecidableEq n] {l u x : n → ℝ} :
    (∀ j : n ⊕ n, boxBoundRhs l u j ≤ (boxBoundMatrix n *ᵥ x) j) ↔
      ∀ i : n, l i ≤ x i ∧ x i ≤ u i := by
  rw [boxBoundMatrix_def, boxBoundRhs_def, Matrix.fromRows_mulVec, one_mulVec, neg_mulVec,
    one_mulVec]
  constructor
  · intro h i
    refine ⟨by simpa using h (Sum.inl i), ?_⟩
    have hr := h (Sum.inr i)
    simp only [Sum.elim_inr, Pi.neg_apply, neg_le_neg_iff] at hr
    exact hr
  · rintro h (i | i)
    · exact (h i).1
    · simpa only [Sum.elim_inr, Pi.neg_apply, neg_le_neg_iff] using (h i).2

/-- The two-sided box-bound matrix `C = [I; -I]` has full column rank (`mulVec` injective). -/
theorem injective_boxBoundMatrix_mulVec [DecidableEq n] :
    Function.Injective (boxBoundMatrix n).mulVec := fun x₁ x₂ h ↦ by
  ext i
  simpa [boxBoundMatrix_def, Matrix.fromRows_mulVec] using congrFun h (Sum.inl i)

section LagrangianAndKKT

variable [Fintype m₁] [Fintype m₂]

/-- Lagrangian function
`L(x, λ, ν) = (1/2) xᵀ H x + xᵀ c - λᵀ (A x - b) - νᵀ (C x - d)` for the general convex QP. -/
noncomputable def qpLagrangian (H : Matrix n n ℝ) (c : n → ℝ) (A : Matrix m₁ n ℝ) (b : m₁ → ℝ)
    (C : Matrix m₂ n ℝ) (d : m₂ → ℝ) (x : n → ℝ) (lam : m₁ → ℝ) (nu : m₂ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (H *ᵥ x)) + x ⬝ᵥ c - lam ⬝ᵥ (A *ᵥ x - b) - nu ⬝ᵥ (C *ᵥ x - d)

/-- Definitional unfolding of `qpLagrangian`. -/
theorem qpLagrangian_def (H : Matrix n n ℝ) (c : n → ℝ) (A : Matrix m₁ n ℝ) (b : m₁ → ℝ)
    (C : Matrix m₂ n ℝ) (d : m₂ → ℝ) (x : n → ℝ) (lam : m₁ → ℝ) (nu : m₂ → ℝ) :
    qpLagrangian H c A b C d x lam nu =
      (1 / 2 : ℝ) * (x ⬝ᵥ (H *ᵥ x)) + x ⬝ᵥ c - lam ⬝ᵥ (A *ᵥ x - b) - nu ⬝ᵥ (C *ᵥ x - d) := by rfl

@[simp, grind =] lemma qpLagrangian_zero_multipliers (H : Matrix n n ℝ) (c : n → ℝ)
    (A : Matrix m₁ n ℝ) (b : m₁ → ℝ) (C : Matrix m₂ n ℝ) (d : m₂ → ℝ) (x : n → ℝ) :
    qpLagrangian H c A b C d x 0 0 = qpGenObj H c x := by
  simp [qpLagrangian_def, qpGenObj_def]

private lemma transpose_mulVec_dotProduct {κ : Type*} [Fintype κ] (M : Matrix κ n ℝ)
    (u : κ → ℝ) (v : n → ℝ) : (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]

private lemma qpLagrangian_add {H : Matrix n n ℝ} (hH : H.IsSymm) (c : n → ℝ)
    (A : Matrix m₁ n ℝ) (b : m₁ → ℝ) (C : Matrix m₂ n ℝ) (d : m₂ → ℝ)
    (x h : n → ℝ) (lam : m₁ → ℝ) (nu : m₂ → ℝ) :
    qpLagrangian H c A b C d (x + h) lam nu - qpLagrangian H c A b C d x lam nu =
      (H *ᵥ x + c - Aᵀ *ᵥ lam - Cᵀ *ᵥ nu) ⬝ᵥ h + (1 / 2 : ℝ) * (h ⬝ᵥ (H *ᵥ h)) := by
  have h1 : lam ⬝ᵥ (A *ᵥ (x + h) - b) - lam ⬝ᵥ (A *ᵥ x - b) = (Aᵀ *ᵥ lam) ⬝ᵥ h := by
    rw [mulVec_add, ← dotProduct_sub, transpose_mulVec_dotProduct]; congr 1; abel
  have h2 : nu ⬝ᵥ (C *ᵥ (x + h) - d) - nu ⬝ᵥ (C *ᵥ x - d) = (Cᵀ *ᵥ nu) ⬝ᵥ h := by
    rw [mulVec_add, ← dotProduct_sub, transpose_mulVec_dotProduct]; congr 1; abel
  have hq : qpGenObj H c (x + h) - qpGenObj H c x =
      (H *ᵥ x + c) ⬝ᵥ h + (1 / 2 : ℝ) * (h ⬝ᵥ (H *ᵥ h)) := by
    rw [qpGenObj_eq_qpObj, qpGenObj_eq_qpObj, Optimization.qpObj_add hH c x h, add_comm c (H *ᵥ x)]
    ring
  rw [qpLagrangian_def, qpLagrangian_def]
  have hsub :
      (1 / 2 : ℝ) * ((x + h) ⬝ᵥ (H *ᵥ (x + h))) + (x + h) ⬝ᵥ c -
        lam ⬝ᵥ (A *ᵥ (x + h) - b) - nu ⬝ᵥ (C *ᵥ (x + h) - d) -
      ((1 / 2 : ℝ) * (x ⬝ᵥ (H *ᵥ x)) + x ⬝ᵥ c - lam ⬝ᵥ (A *ᵥ x - b) - nu ⬝ᵥ (C *ᵥ x - d)) =
      (qpGenObj H c (x + h) - qpGenObj H c x) -
        (lam ⬝ᵥ (A *ᵥ (x + h) - b) - lam ⬝ᵥ (A *ᵥ x - b)) -
        (nu ⬝ᵥ (C *ᵥ (x + h) - d) - nu ⬝ᵥ (C *ᵥ x - d)) := by
    rw [qpGenObj_def, qpGenObj_def]; ring
  rw [hsub, hq, h1, h2, sub_dotProduct, sub_dotProduct]; ring

/-- The Fréchet derivative of `x ↦ qpLagrangian H c A b C d x lam nu` at `x` when `H` is
symmetric is the continuous linear functional `h ↦ (H *ᵥ x + c - Aᵀ *ᵥ lam - Cᵀ *ᵥ nu) ⬝ᵥ h`. -/
theorem hasFDerivAt_qpLagrangian {H : Matrix n n ℝ} (hH : H.IsSymm) (c : n → ℝ)
    (A : Matrix m₁ n ℝ) (b : m₁ → ℝ) (C : Matrix m₂ n ℝ) (d : m₂ → ℝ)
    (x : n → ℝ) (lam : m₁ → ℝ) (nu : m₂ → ℝ) :
    HasFDerivAt (fun z : n → ℝ ↦ qpLagrangian H c A b C d z lam nu)
      (∑ i : n, (H *ᵥ x + c - Aᵀ *ᵥ lam - Cᵀ *ᵥ nu) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let g : n → ℝ := H *ᵥ x + c - Aᵀ *ᵥ lam - Cᵀ *ᵥ nu
  let K : ℝ := (1 / 2 : ℝ) * ∑ i : n, ∑ j : n, |H i j|
  have hK_nn : 0 ≤ K := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hK1 : (0 : ℝ) < K + 1 := by linarith
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : n → ℝ) (div_pos hε hK1)) fun h hh ↦ ?_
  have hh_lt : ‖h‖ < ε / (K + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hlin : (∑ i : n, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i) h =
      g ⬝ᵥ h := by simp [dotProduct]
  have hrem : qpLagrangian H c A b C d (x + h) lam nu - qpLagrangian H c A b C d x lam nu -
      (∑ i : n, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i) h =
      (1 / 2 : ℝ) * (h ⬝ᵥ (H *ᵥ h)) := by
    rw [hlin, qpLagrangian_add hH c A b C d x h lam nu]; ring
  have hcoord : ∀ i : n, |h i| ≤ ‖h‖ := fun i ↦ by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm h i
  have hbound : |h ⬝ᵥ (H *ᵥ h)| ≤ (∑ i : n, ∑ j : n, |H i j|) * ‖h‖ ^ 2 := by
    have heq : h ⬝ᵥ (H *ᵥ h) = ∑ i : n, ∑ j : n, H i j * (h i * h j) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]; simp only [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_mul, sq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hcoord i) (hcoord j) (abs_nonneg _) (norm_nonneg h)) (abs_nonneg _)
  have hKδ : K * (ε / (K + 1)) ≤ ε := by
    simpa [mul_div_assoc] using (div_le_iff₀ hK1).mpr (by nlinarith : K * ε ≤ ε * (K + 1))
  change ‖qpLagrangian H c A b C d (x + h) lam nu - qpLagrangian H c A b C d x lam nu -
      (∑ i : n, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i) h‖ ≤ ε * ‖h‖
  rw [hrem, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |h ⬝ᵥ (H *ᵥ h)|
      ≤ K * ‖h‖ ^ 2 := by
        simpa [K, mul_assoc] using mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 1 / 2)
    _ = K * ‖h‖ * ‖h‖ := by ring
    _ ≤ K * (ε / (K + 1)) * ‖h‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh_lt.le hK_nn) (norm_nonneg h)
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hKδ (norm_nonneg h)

/-- First-order Karush--Kuhn--Tucker conditions for the equality-and-inequality constrained QP. -/
def IsQPGenKKT (H : Matrix n n ℝ) (c : n → ℝ) (A : Matrix m₁ n ℝ) (b : m₁ → ℝ)
    (C : Matrix m₂ n ℝ) (d : m₂ → ℝ) (x : n → ℝ) (lam : m₁ → ℝ) (nu : m₂ → ℝ) : Prop :=
  H *ᵥ x + c - Aᵀ *ᵥ lam - Cᵀ *ᵥ nu = 0 ∧
    A *ᵥ x - b = 0 ∧
    (∀ i, 0 ≤ (C *ᵥ x - d) i) ∧
    nu ⬝ᵥ (C *ᵥ x - d) = 0 ∧
    (∀ i, 0 ≤ nu i)

/-- Definitional unfolding of `IsQPGenKKT`. -/
theorem isQPGenKKT_def (H : Matrix n n ℝ) (c : n → ℝ) (A : Matrix m₁ n ℝ) (b : m₁ → ℝ)
    (C : Matrix m₂ n ℝ) (d : m₂ → ℝ) (x : n → ℝ) (lam : m₁ → ℝ) (nu : m₂ → ℝ) :
    IsQPGenKKT H c A b C d x lam nu =
      (H *ᵥ x + c - Aᵀ *ᵥ lam - Cᵀ *ᵥ nu = 0 ∧ A *ᵥ x - b = 0 ∧
        (∀ i, 0 ≤ (C *ᵥ x - d) i) ∧ nu ⬝ᵥ (C *ᵥ x - d) = 0 ∧ (∀ i, 0 ≤ nu i)) := by rfl

@[simp, grind =] lemma isQPGenKKT_iff {H : Matrix n n ℝ} {c : n → ℝ} {A : Matrix m₁ n ℝ}
    {b : m₁ → ℝ} {C : Matrix m₂ n ℝ} {d : m₂ → ℝ} {x : n → ℝ} {lam : m₁ → ℝ} {nu : m₂ → ℝ} :
    IsQPGenKKT H c A b C d x lam nu ↔
      H *ᵥ x + c - Aᵀ *ᵥ lam - Cᵀ *ᵥ nu = 0 ∧ A *ᵥ x - b = 0 ∧
        (∀ i, 0 ≤ (C *ᵥ x - d) i) ∧ nu ⬝ᵥ (C *ᵥ x - d) = 0 ∧ (∀ i, 0 ≤ nu i) := by rfl

/-- Slack-variable reformulation of the first-order KKT conditions using `S = diagonal s` and
`V = diagonal nu`. -/
def IsQPGenSlackKKT [DecidableEq m₂] (H : Matrix n n ℝ) (c : n → ℝ) (A : Matrix m₁ n ℝ)
    (b : m₁ → ℝ) (C : Matrix m₂ n ℝ) (d : m₂ → ℝ) (x : n → ℝ) (lam : m₁ → ℝ)
    (nu s : m₂ → ℝ) : Prop :=
  H *ᵥ x + c - Aᵀ *ᵥ lam - Cᵀ *ᵥ nu = 0 ∧
    A *ᵥ x - b = 0 ∧
    C *ᵥ x - d - s = 0 ∧
    (Matrix.diagonal s * Matrix.diagonal nu) *ᵥ (fun _ ↦ 1) = 0 ∧
    (∀ i, 0 ≤ s i) ∧
    (∀ i, 0 ≤ nu i)

/-- Definitional unfolding of `IsQPGenSlackKKT`. -/
theorem isQPGenSlackKKT_def [DecidableEq m₂] (H : Matrix n n ℝ) (c : n → ℝ) (A : Matrix m₁ n ℝ)
    (b : m₁ → ℝ) (C : Matrix m₂ n ℝ) (d : m₂ → ℝ) (x : n → ℝ) (lam : m₁ → ℝ)
    (nu s : m₂ → ℝ) :
    IsQPGenSlackKKT H c A b C d x lam nu s =
      (H *ᵥ x + c - Aᵀ *ᵥ lam - Cᵀ *ᵥ nu = 0 ∧ A *ᵥ x - b = 0 ∧ C *ᵥ x - d - s = 0 ∧
        (Matrix.diagonal s * Matrix.diagonal nu) *ᵥ (fun _ ↦ 1) = 0 ∧
        (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ nu i)) := by rfl

@[simp, grind =] lemma isQPGenSlackKKT_iff [DecidableEq m₂] {H : Matrix n n ℝ} {c : n → ℝ}
    {A : Matrix m₁ n ℝ} {b : m₁ → ℝ} {C : Matrix m₂ n ℝ} {d : m₂ → ℝ} {x : n → ℝ}
    {lam : m₁ → ℝ} {nu s : m₂ → ℝ} :
    IsQPGenSlackKKT H c A b C d x lam nu s ↔
      H *ᵥ x + c - Aᵀ *ᵥ lam - Cᵀ *ᵥ nu = 0 ∧ A *ᵥ x - b = 0 ∧ C *ᵥ x - d - s = 0 ∧
        (Matrix.diagonal s * Matrix.diagonal nu) *ᵥ (fun _ ↦ 1) = 0 ∧
        (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ nu i) := by rfl

/-- For coordinatewise nonnegative vectors `s` and `nu`, scalar complementarity `nu ⬝ᵥ s = 0`
is equivalent to coordinatewise complementarity `∀ i, s i * nu i = 0`. -/
theorem dotProduct_eq_zero_iff_forall_mul_eq_zero {s nu : m₂ → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hnu : ∀ i, 0 ≤ nu i) :
    nu ⬝ᵥ s = 0 ↔ ∀ i, s i * nu i = 0 := by
  rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hnu i) (hs i)]
  exact ⟨fun h i ↦ by rw [mul_comm]; exact h i (Finset.mem_univ i),
    fun h i _ ↦ by rw [mul_comm]; exact h i⟩

/-- Exact equivalence between the original KKT conditions and the existence of a slack vector `s`
satisfying the slack-variable KKT conditions. -/
theorem isQPGenKKT_iff_exists_isQPGenSlackKKT [DecidableEq m₂] {H : Matrix n n ℝ} {c : n → ℝ}
    {A : Matrix m₁ n ℝ} {b : m₁ → ℝ} {C : Matrix m₂ n ℝ} {d : m₂ → ℝ} {x : n → ℝ}
    {lam : m₁ → ℝ} {nu : m₂ → ℝ} :
    IsQPGenKKT H c A b C d x lam nu ↔ ∃ s : m₂ → ℝ, IsQPGenSlackKKT H c A b C d x lam nu s := by
  have hdiag : ∀ s : m₂ → ℝ,
      (Matrix.diagonal s * Matrix.diagonal nu) *ᵥ (fun _ ↦ 1) = 0 ↔ ∀ i, s i * nu i = 0 := by
    intro s
    rw [Matrix.diagonal_mul_diagonal, funext_iff]
    exact forall_congr' fun i ↦ by simp [Matrix.mulVec_diagonal]
  constructor
  · rintro ⟨hstat, heq, hineq, hcomp, hnu⟩
    refine ⟨C *ᵥ x - d, hstat, heq, sub_self _, ?_, hineq, hnu⟩
    exact (hdiag _).mpr ((dotProduct_eq_zero_iff_forall_mul_eq_zero hineq hnu).mp hcomp)
  · rintro ⟨s, hstat, heq, hslack, hcomp, hs, hnu⟩
    have hs_eq : s = C *ᵥ x - d := (sub_eq_zero.mp hslack).symm
    subst hs_eq
    refine ⟨hstat, heq, hs, ?_, hnu⟩
    exact (dotProduct_eq_zero_iff_forall_mul_eq_zero hs hnu).mpr ((hdiag _).mp hcomp)

/-- KKT sufficiency for global optimality of a convex QP (`H.PosSemidef`). -/
theorem isQPGenOptimal_of_isQPGenKKT {H : Matrix n n ℝ} (hH : H.PosSemidef) {c : n → ℝ}
    {A : Matrix m₁ n ℝ} {b : m₁ → ℝ} {C : Matrix m₂ n ℝ} {d : m₂ → ℝ}
    {x : n → ℝ} {lam : m₁ → ℝ} {nu : m₂ → ℝ}
    (hkkt : IsQPGenKKT H c A b C d x lam nu) :
    IsQPGenOptimal H c A b C d x := by
  rcases hkkt with ⟨hstat, heq, hineq, hcomp, hnu⟩
  have hAx : A *ᵥ x = b := sub_eq_zero.mp heq
  refine ⟨⟨hAx, fun i ↦ sub_nonneg.mp (hineq i)⟩, fun y hy ↦ ?_⟩
  have hsym : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH.isHermitian
  have hdiff := Optimization.qpObj_sub_eq hsym c x y
  rw [← qpGenObj_eq_qpObj, ← qpGenObj_eq_qpObj] at hdiff
  have hgrad : c + H *ᵥ x = Aᵀ *ᵥ lam + Cᵀ *ᵥ nu := by
    ext i
    have hi := congrFun hstat i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi ⊢; linarith
  have hlinA : (Aᵀ *ᵥ lam) ⬝ᵥ (y - x) = 0 := by
    rw [transpose_mulVec_dotProduct, mulVec_sub, hy.1, hAx, sub_self, dotProduct_zero]
  have hlinC : 0 ≤ (Cᵀ *ᵥ nu) ⬝ᵥ (y - x) := by
    rw [transpose_mulVec_dotProduct, mulVec_sub]
    have hsplit : C *ᵥ y - C *ᵥ x = (C *ᵥ y - d) - (C *ᵥ x - d) := by abel
    rw [hsplit, dotProduct_sub, hcomp, sub_zero]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnu i) (sub_nonneg.mpr (hy.2 i))
  have hquad : 0 ≤ (y - x) ⬝ᵥ (H *ᵥ (y - x)) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (y - x)
  rw [hgrad, add_dotProduct, hlinA, zero_add] at hdiff; linarith

/-- KKT necessity for any global minimizer of a QP with symmetric Hessian `H`, proved by reducing
to `Optimization.exists_isQPKKT_of_isQPPrimalOpt` on the block-inequality encoding. -/
theorem exists_isQPGenKKT_of_isQPGenOptimal {H : Matrix n n ℝ} (hH : H.IsSymm) {c : n → ℝ}
    {A : Matrix m₁ n ℝ} {b : m₁ → ℝ} {C : Matrix m₂ n ℝ} {d : m₂ → ℝ} {x : n → ℝ}
    (hopt : IsQPGenOptimal H c A b C d x) :
    ∃ (lam : m₁ → ℝ) (nu : m₂ → ℝ), IsQPGenKKT H c A b C d x lam nu := by
  obtain ⟨μ, hμ⟩ := Optimization.exists_isQPKKT_of_isQPPrimalOpt hH
    ((isQPGenOptimal_iff_isQPPrimalOpt H c A b C d x).mp hopt)
  let μ₁ : m₁ → ℝ := fun i ↦ μ (Sum.inl (Sum.inl i))
  let μ₂ : m₁ → ℝ := fun i ↦ μ (Sum.inl (Sum.inr i))
  let nu : m₂ → ℝ := fun j ↦ μ (Sum.inr j)
  let lam : m₁ → ℝ := μ₂ - μ₁
  have hμ_vec : μ = Matrix.vec3 μ₁ μ₂ nu := (Matrix.vec3_surjective μ).symm
  have htrans : (genIneqMatrix A C)ᵀ *ᵥ μ = Aᵀ *ᵥ μ₁ - Aᵀ *ᵥ μ₂ - Cᵀ *ᵥ nu := by
    rw [genIneqMatrix, hμ_vec, Matrix.vec3_def, Matrix.transpose_fromRows,
      Matrix.transpose_fromRows, Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim,
      Matrix.transpose_neg, Matrix.transpose_neg, Matrix.neg_mulVec, Matrix.neg_mulVec,
      ← sub_eq_add_neg, ← sub_eq_add_neg]
  have hstat : H *ᵥ x + c - Aᵀ *ᵥ lam - Cᵀ *ᵥ nu = 0 := by
    have h0 := hμ.stationarity
    rw [htrans] at h0
    ext i
    have hi := congrFun h0 i
    simp only [lam, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
    linarith
  have hcomp : nu ⬝ᵥ (C *ᵥ x - d) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := hμ.comp_slack (Sum.inr j)
    have hrow : (genIneqMatrix A C *ᵥ x) (Sum.inr j) = -(C *ᵥ x) j := by
      simp [genIneqMatrix, Matrix.fromRows_mulVec, Matrix.neg_mulVec]
    have hrhs : genIneqRhs b d (Sum.inr j) = -d j := by simp [genIneqRhs]
    rw [hrow, hrhs] at hj
    change nu j * ((C *ᵥ x) j - d j) = 0
    change nu j * (-(C *ᵥ x) j - -d j) = 0 at hj
    linarith
  exact ⟨lam, nu, hstat, sub_eq_zero.mpr hopt.1.1, fun j ↦ sub_nonneg.mpr (hopt.1.2 j), hcomp,
    fun j ↦ hμ.lam_nonneg (Sum.inr j)⟩

/-- Exact KKT necessary-and-sufficient characterization of global optimality for convex QPs
(`H.PosSemidef`). -/
theorem isQPGenOptimal_iff_exists_isQPGenKKT {H : Matrix n n ℝ} (hH : H.PosSemidef)
    (c : n → ℝ) (A : Matrix m₁ n ℝ) (b : m₁ → ℝ) (C : Matrix m₂ n ℝ) (d : m₂ → ℝ) (x : n → ℝ) :
    IsQPGenOptimal H c A b C d x ↔
      ∃ (lam : m₁ → ℝ) (nu : m₂ → ℝ), IsQPGenKKT H c A b C d x lam nu :=
  ⟨exists_isQPGenKKT_of_isQPGenOptimal (Matrix.isHermitian_iff_isSymm.mp hH.isHermitian),
    fun ⟨_, _, hkkt⟩ ↦ isQPGenOptimal_of_isQPGenKKT hH hkkt⟩

end LagrangianAndKKT

end QPFormulation

/-! ### 2. Primal Regularization and Non-Tautology Witnesses -/

section Regularization

/-- Primal regularization: adding `ρ • 1` with `0 < ρ` to a positive semidefinite Hessian `H`
produces a positive definite Hessian `H + ρ • 1`. -/
theorem posDef_add_smul_one_of_posSemidef {n : Type*} [DecidableEq n] {H : Matrix n n ℝ}
    (hH : H.PosSemidef) {ρ : ℝ} (hρ : 0 < ρ) : (H + ρ • (1 : Matrix n n ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add hH (Matrix.PosDef.one.smul hρ)

end Regularization

section Witnesses

private def qpWitnessHessianFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 0

private def qpWitnessEqMatrixFin12 : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Non-tautology witness on `Fin 2`: existence of an infeasible point for `IsQPGenFeasible`. -/
theorem exists_not_isQPGenFeasible_fin2 :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (d x : Fin 2 → ℝ), ¬ IsQPGenFeasible A b C d x := by
  refine ⟨qpWitnessEqMatrixFin12, fun _ ↦ 1, 1, 0, 0, fun h ↦ ?_⟩
  have h0 := congrFun h.1 0; simp [qpWitnessEqMatrixFin12] at h0

/-- Non-tautology witness on `Fin 2`: existence of a feasible point failing `IsQPGenKKT` for every
pair of Lagrange multipliers. -/
theorem exists_not_isQPGenKKT_fin2 :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ)
      (b : Fin 1 → ℝ) (x : Fin 2 → ℝ),
      IsQPGenFeasible A b (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 x ∧
        ¬ ∃ (lam : Fin 1 → ℝ) (nu : Fin 2 → ℝ),
            IsQPGenKKT H c A b (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 x lam nu := by
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then -2 else 2
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let x : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hfeas : IsQPGenFeasible qpWitnessEqMatrixFin12 b (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 x := by
    refine ⟨?_, fun i ↦ by fin_cases i <;> simp [x]⟩
    ext i; fin_cases i
    simp [qpWitnessEqMatrixFin12, b, x, mulVec, dotProduct]
  refine ⟨qpWitnessHessianFin2, c, qpWitnessEqMatrixFin12, b, x, hfeas, ?_⟩
  rintro ⟨lam, nu, hstat, _, _, hcomp, hnu⟩
  have hcoord := (dotProduct_eq_zero_iff_forall_mul_eq_zero (s := x)
    (fun i ↦ by fin_cases i <;> simp [x]) hnu).mp (by simpa using hcomp)
  have hnu0 : nu 0 = 0 := by simpa [x] using hcoord 0
  have hnu1 : nu 1 = 0 := by simpa [x] using hcoord 1
  have hs0 := congrFun hstat 0; have hs1 := congrFun hstat 1
  simp [qpWitnessHessianFin2, qpWitnessEqMatrixFin12, c, x, hnu0, hnu1, mulVec, dotProduct]
    at hs0 hs1
  linarith

end Witnesses

end Papers.arxiv_2104_12916
