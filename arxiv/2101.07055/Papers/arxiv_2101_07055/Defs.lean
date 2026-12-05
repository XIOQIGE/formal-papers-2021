module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Jia-hui Lv, Hang Xiao,
   "Explicit continuation methods with L-BFGS updating formulas for linearly constrained
   optimization problems", arXiv:2101.07055, https://arxiv.org/abs/2101.07055. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Problem, Projector, Gradient Flow, and QR Definitions (`arXiv:2101.07055v1`)

Defines the linearly equality-constrained problem, Lagrangian, KKT predicate, orthogonal
null-space projection matrix, generalized projected gradient flow, explicit continuation step,
and partitioned QR projection formulas.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2101_07055

section LinearProblemDefs
variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- Affine feasible set `{x : EuclideanSpace ℝ n | A.toEuclideanLin x = b}` for `A x = b`. -/
def linearFeasibleSet (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) : Set (EuclideanSpace ℝ n) :=
  {x | A.toEuclideanLin x = b}

theorem linearFeasibleSet_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    linearFeasibleSet A b = {x | A.toEuclideanLin x = b} := rfl

@[simp] theorem mem_linearFeasibleSet_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} : x ∈ linearFeasibleSet A b ↔ A.toEuclideanLin x = b := Iff.rfl

/-- Constrained sublevel set `S_f = {x | f x ≤ f x₀ ∧ x ∈ linearFeasibleSet A b}`. -/
def constrainedLevelSet (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) : Set (EuclideanSpace ℝ n) :=
  {x | f x ≤ f x₀ ∧ x ∈ linearFeasibleSet A b}

theorem constrainedLevelSet_def (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) :
    constrainedLevelSet f A b x₀ = {x | f x ≤ f x₀ ∧ x ∈ linearFeasibleSet A b} := rfl

@[simp] theorem mem_constrainedLevelSet_iff {f : EuclideanSpace ℝ n → ℝ}
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {x₀ x : EuclideanSpace ℝ n} :
    x ∈ constrainedLevelSet f A b x₀ ↔ f x ≤ f x₀ ∧ x ∈ linearFeasibleSet A b := Iff.rfl

end LinearProblemDefs

section KKTAndFlowDefs
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Lagrangian `L(x, lam) = f x + ⟪lam, A.toEuclideanLin x - b⟫_ℝ` for `min {f x | A x = b}`. -/
noncomputable def linearLagrangianFn (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) (lam : EuclideanSpace ℝ m) : ℝ :=
  f x + ⟪lam, A.toEuclideanLin x - b⟫_ℝ

theorem linearLagrangianFn_def (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) (lam : EuclideanSpace ℝ m) :
    linearLagrangianFn f A b x lam = f x + ⟪lam, A.toEuclideanLin x - b⟫_ℝ := rfl

@[simp] theorem linearLagrangianFn_zero_right (f : EuclideanSpace ℝ n → ℝ)
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    linearLagrangianFn f A b x 0 = f x := by simp [linearLagrangianFn]

variable [DecidableEq m]

/-- First-order Karush–Kuhn–Tucker (KKT) optimality conditions for `min {f x | A x = b}`. -/
def IsLinearKKT (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) (lam : EuclideanSpace ℝ m) : Prop :=
  gradient f x + Aᵀ.toEuclideanLin lam = 0 ∧ A.toEuclideanLin x = b

theorem isLinearKKT_def (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) (lam : EuclideanSpace ℝ m) :
    IsLinearKKT f A b x lam =
      (gradient f x + Aᵀ.toEuclideanLin lam = 0 ∧ A.toEuclideanLin x = b) := rfl

@[simp] theorem isLinearKKT_iff {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} {lam : EuclideanSpace ℝ m} :
    IsLinearKKT f A b x lam ↔
      gradient f x + Aᵀ.toEuclideanLin lam = 0 ∧ A.toEuclideanLin x = b := Iff.rfl

/-- Closed-form Lagrange multiplier `kktMultiplier f A x = -(A * Aᵀ)⁻¹ A ∇f(x)`. -/
noncomputable def kktMultiplier (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  -((A * Aᵀ)⁻¹).toEuclideanLin (A.toEuclideanLin (gradient f x))

theorem kktMultiplier_def (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    kktMultiplier f A x = -((A * Aᵀ)⁻¹).toEuclideanLin (A.toEuclideanLin (gradient f x)) := rfl

/-- Closed-form projection matrix `projMatrix A = 1 - Aᵀ * (A * Aᵀ)⁻¹ * A`. -/
noncomputable def projMatrix (A : Matrix m n ℝ) : Matrix n n ℝ := 1 - Aᵀ * (A * Aᵀ)⁻¹ * A

theorem projMatrix_def (A : Matrix m n ℝ) : projMatrix A = 1 - Aᵀ * (A * Aᵀ)⁻¹ * A := rfl

/-- Vector field `-(P H(x) P) (P ∇f(x))` of the generalized projected gradient flow. -/
noncomputable def genProjGradVec (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (H : EuclideanSpace ℝ n → Matrix n n ℝ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  -((projMatrix A * H x * projMatrix A).toEuclideanLin
    ((projMatrix A).toEuclideanLin (gradient f x)))

theorem genProjGradVec_def (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (H : EuclideanSpace ℝ n → Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    genProjGradVec f A H x =
      -((projMatrix A * H x * projMatrix A).toEuclideanLin
        ((projMatrix A).toEuclideanLin (gradient f x))) := rfl

/-- Solution predicate for the generalized projected gradient flow on `[0, ∞)`. -/
def IsGenProjGradFlowSol (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (H : EuclideanSpace ℝ n → Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n)
    (x : ℝ → EuclideanSpace ℝ n) : Prop :=
  x 0 = x₀ ∧ ∀ t ≥ 0, HasDerivAt x (genProjGradVec f A H (x t)) t

theorem isGenProjGradFlowSol_def (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (H : EuclideanSpace ℝ n → Matrix n n ℝ) (x₀ : EuclideanSpace ℝ n)
    (x : ℝ → EuclideanSpace ℝ n) :
    IsGenProjGradFlowSol f A H x₀ x =
      (x 0 = x₀ ∧ ∀ t ≥ 0, HasDerivAt x (genProjGradVec f A H (x t)) t) := rfl

@[simp] theorem isGenProjGradFlowSol_iff {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {H : EuclideanSpace ℝ n → Matrix n n ℝ} {x₀ : EuclideanSpace ℝ n}
    {x : ℝ → EuclideanSpace ℝ n} :
    IsGenProjGradFlowSol f A H x₀ x ↔
      x 0 = x₀ ∧ ∀ t ≥ 0, HasDerivAt x (genProjGradVec f A H (x t)) t := Iff.rfl

/-- Step vector `s_k = -(dt / (1 + dt)) • (P H_k) (P ∇f(x_k))` of the explicit continuation step.
-/
noncomputable def explicitContStep (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (Hk : Matrix n n ℝ) (dt : ℝ) (xk : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  -(dt / (1 + dt)) •
    ((projMatrix A * Hk).toEuclideanLin ((projMatrix A).toEuclideanLin (gradient f xk)))

theorem explicitContStep_def (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (Hk : Matrix n n ℝ) (dt : ℝ) (xk : EuclideanSpace ℝ n) :
    explicitContStep f A Hk dt xk =
      -(dt / (1 + dt)) •
        ((projMatrix A * Hk).toEuclideanLin ((projMatrix A).toEuclideanLin (gradient f xk))) := rfl

@[simp] theorem explicitContStep_zero_dt (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (Hk : Matrix n n ℝ) (xk : EuclideanSpace ℝ n) : explicitContStep f A Hk 0 xk = 0 := by
  simp [explicitContStep]

/-- Next iterate `x_{k+1} = x_k + explicitContStep f A Hk dt xk`. -/
noncomputable def explicitContNext (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (Hk : Matrix n n ℝ) (dt : ℝ) (xk : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  xk + explicitContStep f A Hk dt xk

theorem explicitContNext_def (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (Hk : Matrix n n ℝ) (dt : ℝ) (xk : EuclideanSpace ℝ n) :
    explicitContNext f A Hk dt xk = xk + explicitContStep f A Hk dt xk := rfl

@[simp] theorem explicitContNext_zero_dt (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (Hk : Matrix n n ℝ) (xk : EuclideanSpace ℝ n) : explicitContNext f A Hk 0 xk = xk := by
  simp [explicitContNext]

/-- Closed-form Euclidean projection `x₀ - Aᵀ (A Aᵀ)⁻¹ (A x₀ - b)` onto `linearFeasibleSet A b`. -/
noncomputable def feasibleInit (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x₀ : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  x₀ - (Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin (A.toEuclideanLin x₀ - b)

theorem feasibleInit_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) :
    feasibleInit A b x₀ = x₀ - (Aᵀ * (A * Aᵀ)⁻¹).toEuclideanLin (A.toEuclideanLin x₀ - b) := rfl

/-- Adaptive QR projected-gradient formula switching at `2 * m ≤ n`. -/
noncomputable def qrProjGrad (m n : ℕ) (Q₁ : Matrix (Fin n) (Fin m) ℝ)
    (Q₂ : Matrix (Fin n) (Fin (n - m)) ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  if 2 * m ≤ n then g - Q₁.toEuclideanLin (Q₁ᵀ.toEuclideanLin g)
  else Q₂.toEuclideanLin (Q₂ᵀ.toEuclideanLin g)

theorem qrProjGrad_def (m n : ℕ) (Q₁ : Matrix (Fin n) (Fin m) ℝ)
    (Q₂ : Matrix (Fin n) (Fin (n - m)) ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    qrProjGrad m n Q₁ Q₂ g =
      if 2 * m ≤ n then g - Q₁.toEuclideanLin (Q₁ᵀ.toEuclideanLin g)
      else Q₂.toEuclideanLin (Q₂ᵀ.toEuclideanLin g) := rfl

/-- Reduced right-hand side vector `b_r = (R₁ * R₁ᵀ)⁻¹ (R₁ b)` for `Q₁ᵀ x = b_r`. -/
noncomputable def qrReducedRhs (R₁ : Matrix m m ℝ) (b : EuclideanSpace ℝ m) :
    EuclideanSpace ℝ m :=
  (R₁ * R₁ᵀ)⁻¹.toEuclideanLin (R₁.toEuclideanLin b)

theorem qrReducedRhs_def (R₁ : Matrix m m ℝ) (b : EuclideanSpace ℝ m) :
    qrReducedRhs R₁ b = (R₁ * R₁ᵀ)⁻¹.toEuclideanLin (R₁.toEuclideanLin b) := rfl

/-- QR-factored initial feasible projection `x₀ - Q₁ (Q₁ᵀ x₀ - qrReducedRhs R₁ b)`. -/
noncomputable def qrFeasibleInit (Q₁ : Matrix n m ℝ) (R₁ : Matrix m m ℝ)
    (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  x₀ - Q₁.toEuclideanLin (Q₁ᵀ.toEuclideanLin x₀ - qrReducedRhs R₁ b)

theorem qrFeasibleInit_def (Q₁ : Matrix n m ℝ) (R₁ : Matrix m m ℝ)
    (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) :
    qrFeasibleInit Q₁ R₁ b x₀ =
      x₀ - Q₁.toEuclideanLin (Q₁ᵀ.toEuclideanLin x₀ - qrReducedRhs R₁ b) := rfl

end KKTAndFlowDefs

/-- Trust-region acceptance, time-step adaptation, and L-BFGS safeguard parameters (`Algorithm 1`).
-/
@[ext] structure EptctrParams where
  /-- Trial-step acceptance threshold `η_a`. -/
  ηa : ℝ
  /-- Inner trust-region expansion threshold `η_1`. -/
  η₁ : ℝ
  /-- Time-step expansion factor `γ_1`. -/
  γ₁ : ℝ
  /-- Outer trust-region contraction threshold `η_2`. -/
  η₂ : ℝ
  /-- Time-step contraction factor `γ_2`. -/
  γ₂ : ℝ
  /-- Memoryless L-BFGS curvature safeguard parameter `θ`. -/
  θ : ℝ
  /-- Initial time-stepping size `Δt_0`. -/
  dt₀ : ℝ

/-- State record of the Eptctr iteration (`Algorithm 1`). -/
@[ext] structure EptctrState (n : Type*) [Fintype n] where
  /-- Current primal iterate `x_k`. -/
  x : EuclideanSpace ℝ n
  /-- Current time-stepping size `Δt_k`. -/
  dt : ℝ
  /-- Stored L-BFGS displacement vector `s_{k-1}`. -/
  s : EuclideanSpace ℝ n
  /-- Stored L-BFGS projected-gradient difference vector `y_{k-1}`. -/
  y : EuclideanSpace ℝ n

end Papers.arxiv_2101_07055
