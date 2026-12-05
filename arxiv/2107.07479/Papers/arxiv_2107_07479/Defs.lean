module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Diffenderfer, William W. Hager,
   "NPASA: An algorithm for nonlinear programming -- Motivation and Global Convergence",
   arXiv:2107.07479, https://arxiv.org/abs/2107.07479. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Core Definitions, Optimality Conditions, and Error Estimators for NPASA

Foundational definitions and first/second-order optimality infrastructure for the nonlinear
programming problem analyzed by Diffenderfer and Hager (`arXiv:2107.07479v1`), proved under
standard Lean axioms:

$$\min_{x \in \mathbb{R}^n} f(x) \quad \text{s.t.} \quad h(x) = 0,\quad r(x) := A x - b \le 0.$$

## Main declarations

- **Vector utilities**: `projBox`, `compMin`, `IsNonnegVec`, with clamping/Lipschitz bounds,
  complementarity characterizations, and `norm_compMin_sq_le_inner`.
- **Problem & polyhedral constraints**: `NLProblem`, `NLProblem.hComp`, `NLProblem.row`,
  `NLProblem.r`, `NLProblem.omega`, `NLProblem.feasibleSet`, `NLProblem.activeSet`,
  `NLProblem.isConvexPolyhedron_omega`, `NLProblem.eventually_activeSet_subset`, and the bridge
  `NLProblem.toNonlinearProgram` to `Optimization.NonlinearProgram`.
- **Lagrangians & Jacobians**: `NLProblem.jacobianH`, `NLProblem.jacobianHTranspose`,
  `NLProblem.lagrangian`, `NLProblem.lagrangianGradX`, `NLProblem.augLagrangian`,
  `NLProblem.penalizedLagrangian`, and their exact gradient and adjoint identities.
- **Constraint qualification & optimality conditions**: `NLProblem.HasLICQ`, local LICQ
  persistence and uniform coercivity (`HasLICQ.exists_uniform_coercivity`), `NLProblem.IsKKT`,
  `NLProblem.kktMultipliers`, `NLProblem.exists_isKKT_of_isLocalMinOn_hasLICQ`,
  `NLProblem.HasStrictComplementarity`, `NLProblem.criticalCone`, and `NLProblem.HasSOSC`.
- **Error estimators**: `NLProblem.domainD0`, `NLProblem.errorMult0`, `NLProblem.errorMult1`,
  `NLProblem.errorCon`, `NLProblem.error0`, `NLProblem.error1`, square decompositions, KKT
  zero-characterizations, and the comparison inequalities `errorMult1_le_errorMult0` and
  `error1_le_error0`.

## Source correspondence

- `\label{prob:main-nlp}`, `\label{def:r(x)}`, `\label{subsec:notation}`: `NLProblem`,
  `NLProblem.r`, `NLProblem.omega`, `NLProblem.feasibleSet`, `NLProblem.activeSet`, `projBox`.
- `\label{sec:Error-Estimators}`, `\label{def:E0}`, `\label{def:E1}`, `\label{def:Em0}`,
  `\label{def:Em1}`, `\label{def:Ec}`, `\label{eq:E=Em+Ec}`, `\label{lem:E0-E1-relationship}`:
  `compMin`, `NLProblem.lagrangian`, `NLProblem.domainD0`, `NLProblem.errorMult0`,
  `NLProblem.errorMult1`, `NLProblem.errorCon`, `NLProblem.error0`, `NLProblem.error1`,
  `NLProblem.error0_sq_eq`, `NLProblem.error1_sq_eq`, `NLProblem.errorMult1_le_errorMult0`,
  `NLProblem.error1_le_error0`.
- `\label{def:augmented-Lagrangian}`, `\label{def:penalized-Lagrangian}`:
  `NLProblem.augLagrangian`, `NLProblem.penalizedLagrangian`.
- `\label{appendixa}`, `\label{def:licq}`, `\label{thm:kkt}`, `\label{def:scs}`:
  `NLProblem.HasLICQ`, `NLProblem.IsKKT`, `NLProblem.exists_isKKT_of_isLocalMinOn_hasLICQ`,
  `NLProblem.HasStrictComplementarity`, `NLProblem.criticalCone`, `NLProblem.HasSOSC`.

## Convention notes

The active set `NLProblem.activeSet` uses the affine constraint `r_i(x) = 0`, matching the
complementarity condition `r_i(x^*) μ_i^* = 0` throughout the paper rather than the typographical
`a_i^T x = 0` in the notation summary.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

noncomputable section

namespace Papers.arxiv_2107_07479

/-! ### 1. Vector Utilities and Componentwise Operations -/

section VectorUtilities

/-- Componentwise Euclidean projection (clamping) of `x` onto the box `[a, b]^k`. -/
def projBox {k : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j ↦ max a (min b (x j)))

theorem projBox_def {k : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    projBox a b x = WithLp.toLp 2 (fun j ↦ max a (min b (x j))) := rfl

@[simp, grind =] theorem projBox_apply {k : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin k))
    (j : Fin k) : projBox a b x j = max a (min b (x j)) := rfl

/-- When `a ≤ b`, every component of `projBox a b x` lies in `[a, b]`. -/
theorem projBox_mem_Icc {k : ℕ} {a b : ℝ} (hab : a ≤ b) (x : EuclideanSpace ℝ (Fin k))
    (j : Fin k) : a ≤ projBox a b x j ∧ projBox a b x j ≤ b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

/-- `projBox a b` fixes every vector whose components lie in `[a, b]`. -/
theorem projBox_eq_self {k : ℕ} {a b : ℝ} {x : EuclideanSpace ℝ (Fin k)}
    (hx : ∀ j, a ≤ x j ∧ x j ≤ b) : projBox a b x = x := by
  ext j; simp only [projBox_apply, min_eq_right (hx j).2, max_eq_right (hx j).1]

/-- Idempotence of `projBox a b` when `a ≤ b`. -/
theorem projBox_idem {k : ℕ} {a b : ℝ} (hab : a ≤ b) (x : EuclideanSpace ℝ (Fin k)) :
    projBox a b (projBox a b x) = projBox a b x :=
  projBox_eq_self (projBox_mem_Icc hab x)

private lemma abs_clamp_sub_le (a b s t : ℝ) :
    |max a (min b s) - max a (min b t)| ≤ |s - t| := by
  have h1 : s - t ≤ |s - t| := le_abs_self _
  have h2 : -(s - t) ≤ |s - t| := neg_le_abs _
  simp only [abs_le, max_def, min_def]
  split_ifs <;> constructor <;> linarith

/-- `projBox a b` is non-expansive (`1`-Lipschitz) in Euclidean norm. -/
theorem norm_projBox_sub_le {k : ℕ} (a b : ℝ) (x y : EuclideanSpace ℝ (Fin k)) :
    ‖projBox a b x - projBox a b y‖ ≤ ‖x - y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [PiLp.sub_apply, projBox_apply, Real.norm_eq_abs] using
    sq_le_sq.2 (by simpa [abs_abs] using abs_clamp_sub_le a b (x j) (y j))

/-- `projBox a b` is `1`-Lipschitz. -/
theorem lipschitzWith_one_projBox {k : ℕ} (a b : ℝ) :
    LipschitzWith 1 (projBox (k := k) a b) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using norm_projBox_sub_le a b x y

/-- Symmetric box projection bound `‖projBox (-barLam) barLam x‖ ≤ √k * barLam` for `0 ≤ barLam`. -/
theorem norm_projBox_le {k : ℕ} {barLam : ℝ} (hbar : 0 ≤ barLam)
    (x : EuclideanSpace ℝ (Fin k)) :
    ‖projBox (-barLam) barLam x‖ ≤ Real.sqrt k * barLam := by
  have hrhs : 0 ≤ Real.sqrt k * barLam := mul_nonneg (Real.sqrt_nonneg _) hbar
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs, EuclideanSpace.norm_sq_eq, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg k)]
  calc
    ∑ j : Fin k, ‖projBox (-barLam) barLam x j‖ ^ 2
        ≤ ∑ _j : Fin k, barLam ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hmem := projBox_mem_Icc (neg_le_self hbar) x j
          rw [Real.norm_eq_abs]
          exact sq_le_sq.2 (by rw [abs_of_nonneg hbar, abs_abs]; exact abs_le.2 hmem)
    _ = (k : ℝ) * barLam ^ 2 := by simp

/-- Componentwise minimum `Φ(u, v)` with `(compMin u v) i = min (u i) (v i)`. -/
def compMin {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ min (u i) (v i))

theorem compMin_def {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    compMin u v = WithLp.toLp 2 (fun i ↦ min (u i) (v i)) := rfl

@[simp, grind =] theorem compMin_apply {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    compMin u v i = min (u i) (v i) := rfl

/-- Symmetry of the componentwise minimum `compMin`. -/
theorem compMin_comm {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    compMin u v = compMin v u := by ext i; exact min_comm (u i) (v i)

/-- Continuity of the componentwise minimum `(u, v) ↦ compMin u v`. -/
theorem continuous_compMin {m : ℕ} :
    Continuous
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ compMin p.1 p.2) := by
  let e : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearEquiv.symm
  refine e.continuous.comp (continuous_pi fun i ↦ ?_)
  exact ((EuclideanSpace.proj i).continuous.comp continuous_fst).min
    ((EuclideanSpace.proj i).continuous.comp continuous_snd)

/-- `compMin u v = 0` iff `u` and `v` are componentwise nonnegative and complementary. -/
theorem compMin_eq_zero_iff {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    compMin u v = 0 ↔ ∀ i, 0 ≤ u i ∧ 0 ≤ v i ∧ u i * v i = 0 := by
  constructor
  · intro h i
    have hi : min (u i) (v i) = 0 := by simpa [compMin_apply] using congr_arg (fun w ↦ w i) h
    have hu : 0 ≤ u i := hi ▸ min_le_left _ _
    have hv : 0 ≤ v i := hi ▸ min_le_right _ _
    rcases min_cases (u i) (v i) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · exact ⟨hu, hv, by rw [hmin.symm.trans hi, zero_mul]⟩
    · exact ⟨hu, hv, by rw [hmin.symm.trans hi, mul_zero]⟩
  · intro h; ext i; obtain ⟨hu, hv, hmul⟩ := h i
    simp only [compMin_apply, PiLp.zero_apply]
    rcases mul_eq_zero.1 hmul with hu0 | hv0
    · rw [hu0, min_eq_left hv]
    · rw [hv0, min_eq_right hu]

/-- Pointwise inner-product upper bound: for componentwise nonnegative `u, v`,
`‖compMin u v‖ ^ 2 ≤ ⟪u, v⟫_ℝ`. -/
theorem norm_compMin_sq_le_inner {m : ℕ} {u v : EuclideanSpace ℝ (Fin m)}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    ‖compMin u v‖ ^ 2 ≤ ⟪u, v⟫_ℝ := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hmin_nn : 0 ≤ min (u i) (v i) := le_min (hu i) (hv i)
  rw [compMin_apply, Real.norm_eq_abs, sq_abs, sq]
  exact mul_le_mul (min_le_right _ _) (min_le_left _ _) hmin_nn (hv i)

/-- Componentwise nonnegativity predicate `∀ i, 0 ≤ v i` on `EuclideanSpace ℝ (Fin k)`. -/
def IsNonnegVec {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : Prop := ∀ i, 0 ≤ v i

theorem isNonnegVec_def {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    IsNonnegVec v = (∀ i, 0 ≤ v i) := rfl

@[simp, grind =] theorem isNonnegVec_iff {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    IsNonnegVec v ↔ ∀ i, 0 ≤ v i := Iff.rfl

theorem isNonnegVec_zero {k : ℕ} : IsNonnegVec (0 : EuclideanSpace ℝ (Fin k)) := fun _ ↦ le_rfl

theorem isNonnegVec_add {k : ℕ} {u v : EuclideanSpace ℝ (Fin k)}
    (hu : IsNonnegVec u) (hv : IsNonnegVec v) : IsNonnegVec (u + v) :=
  fun i ↦ add_nonneg (hu i) (hv i)

theorem isNonnegVec_smul {k : ℕ} {c : ℝ} {v : EuclideanSpace ℝ (Fin k)}
    (hc : 0 ≤ c) (hv : IsNonnegVec v) : IsNonnegVec (c • v) :=
  fun i ↦ mul_nonneg hc (hv i)

/-- The nonnegative orthant `{v | IsNonnegVec v}` is a convex polyhedron. -/
theorem isConvexPolyhedron_setOf_isNonnegVec {k : ℕ} :
    TauCeti.IsConvexPolyhedron {v : EuclideanSpace ℝ (Fin k) | IsNonnegVec v} := by
  have heq : {v : EuclideanSpace ℝ (Fin k) | IsNonnegVec v} =
      {v : EuclideanSpace ℝ (Fin k) |
        ∀ i : Fin k, ⟪-EuclideanSpace.single i (1 : ℝ), v⟫_ℝ ≤ 0} := by
    ext v
    simp only [Set.mem_ofPred_eq, isNonnegVec_iff, inner_neg_left,
      EuclideanSpace.inner_single_left, map_one, one_mul, neg_nonpos]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_halfspaceInter
    (fun i : Fin k ↦ -EuclideanSpace.single i (1 : ℝ)) (fun _ ↦ 0)

end VectorUtilities

/-! ### 2. Nonlinear Programming Problem, Polyhedron `Ω`, and `NonlinearProgram` Bridge -/

/-- The general nonlinear programming problem with nonlinear equality constraints `h(x) = 0` and
polyhedral linear inequality constraints `r(x) := A x - b ≤ 0` on `EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure NLProblem (n ℓ m : ℕ) where
  /-- Objective function `f : ℝ^n → ℝ`. -/
  f : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Nonlinear equality constraint map `h : ℝ^n → ℝ^ℓ`. -/
  h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)
  /-- Linear inequality constraint matrix `A ∈ ℝ^{m × n}`. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Linear inequality right-hand side `b ∈ ℝ^m`. -/
  b : EuclideanSpace ℝ (Fin m)

namespace NLProblem

variable {n ℓ m : ℕ}

/-- The `i`-th scalar component of the equality constraint map `P.h`. -/
def hComp (P : NLProblem n ℓ m) (i : Fin ℓ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := P.h x i

theorem hComp_def (P : NLProblem n ℓ m) (i : Fin ℓ) : P.hComp i = fun x ↦ P.h x i := rfl

@[simp, grind =] theorem hComp_apply (P : NLProblem n ℓ m) (i : Fin ℓ)
    (x : EuclideanSpace ℝ (Fin n)) : P.hComp i x = P.h x i := rfl

/-- `P.h` is differentiable at `x` iff every component `P.hComp i` is differentiable at `x`. -/
theorem differentiableAt_h_iff (P : NLProblem n ℓ m) {x : EuclideanSpace ℝ (Fin n)} :
    DifferentiableAt ℝ P.h x ↔ ∀ i, DifferentiableAt ℝ (P.hComp i) x := by
  let e : EuclideanSpace ℝ (Fin ℓ) ≃L[ℝ] (Fin ℓ → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin ℓ → ℝ)).toContinuousLinearEquiv
  have h1 : DifferentiableAt ℝ P.h x ↔ DifferentiableAt ℝ (e ∘ P.h) x :=
    ⟨fun hh ↦ e.differentiableAt.comp x hh,
     fun hh ↦ by simpa [Function.comp_def] using e.symm.differentiableAt.comp x hh⟩
  rw [h1, differentiableAt_pi]; rfl

/-- `P.h` is `C^k` at `x` iff every component `P.hComp i` is `C^k` at `x`. -/
theorem contDiffAt_h_iff {k : WithTop ℕ∞} (P : NLProblem n ℓ m) {x : EuclideanSpace ℝ (Fin n)} :
    ContDiffAt ℝ k P.h x ↔ ∀ i, ContDiffAt ℝ k (P.hComp i) x := by
  let e : EuclideanSpace ℝ (Fin ℓ) ≃L[ℝ] (Fin ℓ → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin ℓ → ℝ)).toContinuousLinearEquiv
  have h1 : ContDiffAt ℝ k P.h x ↔ ContDiffAt ℝ k (e ∘ P.h) x :=
    ⟨fun hh ↦ e.contDiff.contDiffAt.comp x hh,
     fun hh ↦ by simpa [Function.comp_def] using e.symm.contDiff.contDiffAt.comp x hh⟩
  rw [h1, contDiffAt_pi]; rfl

/-- The `i`-th row of `P.A` viewed as a vector in `EuclideanSpace ℝ (Fin n)`. -/
def row (P : NLProblem n ℓ m) (i : Fin m) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (P.A i)

theorem row_def (P : NLProblem n ℓ m) (i : Fin m) : P.row i = WithLp.toLp 2 (P.A i) := rfl

@[simp, grind =] theorem row_apply (P : NLProblem n ℓ m) (i : Fin m) (j : Fin n) :
    P.row i j = P.A i j := rfl

/-- Linear inequality residual map `r(x) := A x - b`. -/
def r (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (P.A *ᵥ x.ofLp - P.b.ofLp)

theorem r_def (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) :
    P.r x = WithLp.toLp 2 (P.A *ᵥ x.ofLp - P.b.ofLp) := rfl

@[simp, grind =] theorem r_apply (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    P.r x i = (P.A *ᵥ x.ofLp) i - P.b i := rfl

/-- Each component `(P.r x) i` equals `⟪P.row i, x⟫_ℝ - P.b i`. -/
theorem r_apply_eq_inner (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    P.r x i = ⟪P.row i, x⟫_ℝ - P.b i := by
  rw [r_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, row_def, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Difference of linear constraint residuals `P.r x - P.r y`. -/
theorem r_sub_r (P : NLProblem n ℓ m) (x y : EuclideanSpace ℝ (Fin n)) :
    P.r x - P.r y = WithLp.toLp 2 (P.A *ᵥ (x - y).ofLp) := by
  ext i
  change ((P.A *ᵥ x.ofLp) i - P.b i) - ((P.A *ᵥ y.ofLp) i - P.b i) =
    (P.A *ᵥ (x.ofLp - y.ofLp)) i
  rw [Matrix.mulVec_sub, Pi.sub_apply]; ring

/-- The linear map `x ↦ WithLp.toLp 2 (P.A *ᵥ x.ofLp)` as a `ContinuousLinearMap`. -/
def matCLM (P : NLProblem n ℓ m) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (P.A *ᵥ x.ofLp)
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul] }

@[simp, grind =] theorem matCLM_apply (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) :
    P.matCLM x = WithLp.toLp 2 (P.A *ᵥ x.ofLp) := rfl

/-- Transpose-matrix action expressed as a linear combination of the rows `P.row i`. -/
theorem toLp_transpose_mulVec (P : NLProblem n ℓ m) (μ : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp) = ∑ i : Fin m, μ i • P.row i := by
  ext j
  change (P.Aᵀ *ᵥ μ.ofLp) j = (∑ i : Fin m, μ i • P.row i).ofLp j
  rw [WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change P.A i j * μ i = μ i * P.A i j; exact mul_comm _ _

/-- Adjoint identity `⟪P.matCLM dx, μ⟫_ℝ = ⟪dx, WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp)⟫_ℝ`. -/
theorem inner_matCLM (P : NLProblem n ℓ m) (dx : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) :
    ⟪P.matCLM dx, μ⟫_ℝ = ⟪dx, WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp)⟫_ℝ := by
  rw [P.toLp_transpose_mulVec, inner_sum, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, matCLM_apply, WithLp.ofLp_toLp, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, row_def, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp]

/-- Affine decomposition `P.r x = P.matCLM x - P.b`. -/
theorem r_eq_matCLM_sub (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) :
    P.r x = P.matCLM x - P.b := by ext i; rfl

/-- Fréchet derivative of `P.r` is `P.matCLM`. -/
theorem hasFDerivAt_r (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt P.r P.matCLM x := by
  have heq : P.r = fun y ↦ P.matCLM y - P.b := funext P.r_eq_matCLM_sub
  rw [heq]; exact P.matCLM.hasFDerivAt.sub_const P.b

theorem contDiff_r (P : NLProblem n ℓ m) {k : WithTop ℕ∞} : ContDiff ℝ k P.r := by
  have heq : P.r = fun y ↦ P.matCLM y - P.b := funext P.r_eq_matCLM_sub
  rw [heq]; exact P.matCLM.contDiff.sub contDiff_const

theorem continuous_r (P : NLProblem n ℓ m) : Continuous P.r := (P.contDiff_r (k := 0)).continuous

/-- `P.r` is globally Lipschitz with constant `‖P.matCLM‖₊`. -/
theorem lipschitzWith_r (P : NLProblem n ℓ m) : LipschitzWith ‖P.matCLM‖₊ P.r :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, P.r_sub_r]; exact P.matCLM.le_opNorm (x - y)

/-- Fréchet derivative of each scalar component `y ↦ P.r y i` is `innerSL ℝ (P.row i)`. -/
theorem hasFDerivAt_r_comp (P : NLProblem n ℓ m) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y ↦ P.r y i) (innerSL ℝ (P.row i)) x := by
  have heq : (fun y ↦ P.r y i) = fun y ↦ innerSL ℝ (P.row i) y - P.b i :=
    funext fun y ↦ P.r_apply_eq_inner y i
  rw [heq]; exact (innerSL ℝ (P.row i)).hasFDerivAt.sub_const (P.b i)

/-- Gradient of each scalar component `y ↦ P.r y i` is `P.row i`. -/
theorem hasGradientAt_r_comp (P : NLProblem n ℓ m) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ P.r y i) (P.row i) x := by
  rw [hasGradientAt_iff_hasFDerivAt]; exact P.hasFDerivAt_r_comp i x

theorem fderiv_r_comp (P : NLProblem n ℓ m) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ P.r y i) x = innerSL ℝ (P.row i) := (P.hasFDerivAt_r_comp i x).fderiv

theorem gradient_r_comp (P : NLProblem n ℓ m) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y ↦ P.r y i) x = P.row i := (P.hasGradientAt_r_comp i x).gradient

theorem contDiff_r_comp (P : NLProblem n ℓ m) (i : Fin m) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun y ↦ P.r y i) := (EuclideanSpace.proj i).contDiff.comp P.contDiff_r

theorem differentiableAt_r_comp (P : NLProblem n ℓ m) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun y ↦ P.r y i) x := (P.hasFDerivAt_r_comp i x).differentiableAt

/-- Polyhedral constraint set `Ω := {x | ∀ i, P.r x i ≤ 0}`. -/
def omega (P : NLProblem n ℓ m) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, P.r x i ≤ 0}

theorem omega_def (P : NLProblem n ℓ m) : P.omega = {x | ∀ i, P.r x i ≤ 0} := rfl

@[simp, grind =] theorem mem_omega_iff (P : NLProblem n ℓ m) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.omega ↔ ∀ i, P.r x i ≤ 0 := Iff.rfl

/-- `P.omega` is a convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_omega (P : NLProblem n ℓ m) : TauCeti.IsConvexPolyhedron P.omega := by
  have heq : P.omega =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin m, ⟪P.row i, x⟫_ℝ ≤ P.b i} := by
    ext x; simp only [mem_omega_iff, Set.mem_ofPred_eq, P.r_apply_eq_inner, sub_nonpos]
  rw [heq]; exact TauCeti.isConvexPolyhedron_halfspaceInter P.row (fun i ↦ P.b i)

theorem isClosed_omega (P : NLProblem n ℓ m) : IsClosed P.omega :=
  P.isConvexPolyhedron_omega.isClosed

theorem convex_omega (P : NLProblem n ℓ m) : Convex ℝ P.omega :=
  P.isConvexPolyhedron_omega.convex

/-- Full feasible set `{x ∈ P.omega | P.h x = 0}` of the nonlinear program. -/
def feasibleSet (P : NLProblem n ℓ m) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ P.omega | P.h x = 0}

theorem feasibleSet_def (P : NLProblem n ℓ m) : P.feasibleSet = {x ∈ P.omega | P.h x = 0} := rfl

@[simp, grind =] theorem mem_feasibleSet_iff (P : NLProblem n ℓ m)
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ P.feasibleSet ↔ x ∈ P.omega ∧ P.h x = 0 := Iff.rfl

/-- Active inequality index set `A(x) := {i | P.r x i = 0}` at `x`. -/
def activeSet (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) : Set (Fin m) :=
  {i | P.r x i = 0}

theorem activeSet_def (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) :
    P.activeSet x = {i | P.r x i = 0} := rfl

@[simp, grind =] theorem mem_activeSet_iff (P : NLProblem n ℓ m) {x : EuclideanSpace ℝ (Fin n)}
    {i : Fin m} : i ∈ P.activeSet x ↔ P.r x i = 0 := Iff.rfl

/-- Conversion of `P : NLProblem n ℓ m` to an `Optimization.NonlinearProgram` with inequality
constraints `g_i(x) = -r_i(x) ≥ 0`. -/
def toNonlinearProgram (P : NLProblem n ℓ m) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin ℓ) (Fin m) where
  obj := P.f
  eqCon := P.hComp
  ineqCon := fun i x ↦ -P.r x i

@[simp, grind =] theorem toNonlinearProgram_obj (P : NLProblem n ℓ m) :
    P.toNonlinearProgram.obj = P.f := rfl

@[simp, grind =] theorem toNonlinearProgram_eqCon (P : NLProblem n ℓ m) :
    P.toNonlinearProgram.eqCon = P.hComp := rfl

@[simp, grind =] theorem toNonlinearProgram_ineqCon (P : NLProblem n ℓ m) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) : P.toNonlinearProgram.ineqCon i x = -P.r x i := rfl

/-- Feasibility in `P.toNonlinearProgram` coincides with membership in `P.feasibleSet`. -/
theorem toNonlinearProgram_isFeasible_iff (P : NLProblem n ℓ m)
    {x : EuclideanSpace ℝ (Fin n)} :
    P.toNonlinearProgram.IsFeasible x ↔ x ∈ P.feasibleSet := by
  simp only [Optimization.NonlinearProgram.isFeasible_iff, toNonlinearProgram_eqCon,
    toNonlinearProgram_ineqCon, mem_feasibleSet_iff, mem_omega_iff, neg_nonneg]
  exact ⟨fun ⟨hh, hr⟩ ↦ ⟨hr, by ext i; exact hh i⟩,
    fun ⟨hr, hh⟩ ↦ ⟨fun i ↦ by rw [hComp_apply, hh]; rfl, hr⟩⟩

@[simp] theorem toNonlinearProgram_feasibleSet (P : NLProblem n ℓ m) :
    P.toNonlinearProgram.feasibleSet = P.feasibleSet := by
  ext x; exact P.toNonlinearProgram_isFeasible_iff

@[simp] theorem toNonlinearProgram_activeSet (P : NLProblem n ℓ m)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.toNonlinearProgram.activeSet x = P.activeSet x := by
  ext i; rw [Optimization.NonlinearProgram.mem_activeSet_iff, mem_activeSet_iff,
    toNonlinearProgram_ineqCon, neg_eq_zero]

/-- The active set is locally non-expanding around any point `x`. -/
theorem eventually_activeSet_subset (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᶠ y in 𝓝 x, P.activeSet y ⊆ P.activeSet x := by
  have h := P.toNonlinearProgram.eventually_activeSet_subset (x := x)
    (fun i ↦ ((P.contDiff_r_comp i (k := 0)).continuous.neg).continuousAt)
  simpa only [toNonlinearProgram_activeSet] using h

@[simp] theorem fderiv_toNonlinearProgram_ineqCon (P : NLProblem n ℓ m) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (P.toNonlinearProgram.ineqCon i) x = -innerSL ℝ (P.row i) :=
  (P.hasFDerivAt_r_comp i x).neg.fderiv

@[simp] theorem gradient_toNonlinearProgram_ineqCon (P : NLProblem n ℓ m) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (P.toNonlinearProgram.ineqCon i) x = -P.row i := by
  have h : HasGradientAt (P.toNonlinearProgram.ineqCon i) (-P.row i) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    exact (P.hasFDerivAt_r_comp i x).neg
  exact h.gradient

/-! ### 3. Jacobians, Lagrangian, Augmented Lagrangian, and Penalized Lagrangian -/

/-- Directional action of the equality constraint Jacobian `∇h(x) dx := fderiv ℝ P.h x dx`. -/
def jacobianH (P : NLProblem n ℓ m) (x dx : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin ℓ) :=
  fderiv ℝ P.h x dx

/-- Definitional unfolding of `NLProblem.jacobianH`. -/
theorem jacobianH_def (P : NLProblem n ℓ m) (x dx : EuclideanSpace ℝ (Fin n)) :
    P.jacobianH x dx = fderiv ℝ P.h x dx := rfl

/-- Transpose action of the equality constraint Jacobian:
`∇h(x)ᵀ λ := ∑ i, λ_i ∇h_i(x)`. -/
def jacobianHTranspose (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin ℓ, lam i • ∇ (P.hComp i) x

/-- Definitional unfolding of `NLProblem.jacobianHTranspose`. -/
theorem jacobianHTranspose_def (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) :
    P.jacobianHTranspose x lam = ∑ i : Fin ℓ, lam i • ∇ (P.hComp i) x := rfl

@[simp] theorem jacobianHTranspose_zero (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) :
    P.jacobianHTranspose x 0 = 0 := by
  simp [jacobianHTranspose_def]

theorem jacobianHTranspose_add (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin ℓ)) :
    P.jacobianHTranspose x (lam₁ + lam₂) =
      P.jacobianHTranspose x lam₁ + P.jacobianHTranspose x lam₂ := by
  simp only [jacobianHTranspose_def, PiLp.add_apply, add_smul, Finset.sum_add_distrib]

theorem jacobianHTranspose_smul (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (lam : EuclideanSpace ℝ (Fin ℓ)) :
    P.jacobianHTranspose x (c • lam) = c • P.jacobianHTranspose x lam := by
  simp only [jacobianHTranspose_def, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Component evaluation of `P.jacobianH`: `(P.jacobianH x dx) i = ⟪∇(h_i)(x), dx⟫_ℝ`. -/
theorem jacobianH_apply (P : NLProblem n ℓ m) {x : EuclideanSpace ℝ (Fin n)}
    (hh : DifferentiableAt ℝ P.h x) (dx : EuclideanSpace ℝ (Fin n)) (i : Fin ℓ) :
    P.jacobianH x dx i = ⟪∇ (P.hComp i) x, dx⟫_ℝ := by
  have hcomp : HasFDerivAt (P.hComp i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ P.h x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hh.hasFDerivAt
  have hf : fderiv ℝ (P.hComp i) x dx = P.jacobianH x dx i := by
    rw [hcomp.fderiv]; rfl
  rw [← hf]
  change _ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ (P.hComp i) x)) dx
  simp [gradient]

/-- Adjoint identity `⟪P.jacobianH x dx, lam⟫_ℝ = ⟪dx, P.jacobianHTranspose x lam⟫_ℝ`. -/
theorem inner_jacobianH (P : NLProblem n ℓ m) {x : EuclideanSpace ℝ (Fin n)}
    (hh : DifferentiableAt ℝ P.h x) (dx : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) :
    ⟪P.jacobianH x dx, lam⟫_ℝ = ⟪dx, P.jacobianHTranspose x lam⟫_ℝ := by
  rw [jacobianHTranspose_def, inner_sum, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [P.jacobianH_apply hh dx i, real_inner_comm dx, mul_comm]

/-- The Lagrangian `L(x, λ, μ) := f(x) + ⟪λ, h(x)⟫ + ⟪μ, r(x)⟫`. -/
def lagrangian (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.f x + ⟪lam, P.h x⟫_ℝ + ⟪μ, P.r x⟫_ℝ

/-- Definitional unfolding of `NLProblem.lagrangian`. -/
theorem lagrangian_def (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    P.lagrangian x lam μ = P.f x + ⟪lam, P.h x⟫_ℝ + ⟪μ, P.r x⟫_ℝ := rfl

@[simp, grind =] theorem lagrangian_apply (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    P.lagrangian x lam μ = P.f x + ⟪lam, P.h x⟫_ℝ + ⟪μ, P.r x⟫_ℝ := rfl

/-- Agreement between `P.lagrangian` and `P.toNonlinearProgram.lagrangian` (with equality
multiplier sign flipped to match `f - ∑ μ_i h_i - ∑ λ_j (-r_j)`). -/
theorem lagrangian_eq_toNonlinearProgram (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    P.lagrangian x lam μ = P.toNonlinearProgram.lagrangian x (-lam.ofLp) μ.ofLp := by
  rw [lagrangian_apply, Optimization.NonlinearProgram.lagrangian_apply,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, toNonlinearProgram_obj, toNonlinearProgram_eqCon,
    toNonlinearProgram_ineqCon, hComp_apply, Pi.neg_apply, neg_mul, mul_neg,
    Finset.sum_neg_distrib, sub_neg_eq_add]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Gradient of the Lagrangian with respect to `x`: `∇_x L(x, λ, μ)`. -/
def lagrangianGradX (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  ∇ (fun y ↦ P.lagrangian y lam μ) x

/-- Definitional unfolding of `NLProblem.lagrangianGradX`. -/
theorem lagrangianGradX_def (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    P.lagrangianGradX x lam μ = ∇ (fun y ↦ P.lagrangian y lam μ) x := rfl

/-- `HasGradientAt` rule for the Lagrangian with respect to `x`. -/
theorem hasGradientAt_lagrangian (P : NLProblem n ℓ m) {x : EuclideanSpace ℝ (Fin n)}
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    HasGradientAt (fun y ↦ P.lagrangian y lam μ)
      (∇ P.f x + P.jacobianHTranspose x lam + WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp)) x := by
  have heq : (fun y ↦ P.lagrangian y lam μ) =
      fun y ↦ P.toNonlinearProgram.lagrangian y (-lam.ofLp) μ.ofLp :=
    funext fun y ↦ P.lagrangian_eq_toNonlinearProgram y lam μ
  rw [heq]
  have hhComp : ∀ i, DifferentiableAt ℝ (P.hComp i) x := (P.differentiableAt_h_iff).1 hh
  have hgrad := P.toNonlinearProgram.hasGradientAt_lagrangian hf.hasGradientAt
    (fun i ↦ (hhComp i).hasGradientAt)
    (fun j ↦ ((P.differentiableAt_r_comp j x).neg).hasGradientAt)
    (μ := -lam.ofLp) (lam := μ.ofLp)
  have hvec : ∇ P.toNonlinearProgram.obj x -
      (∑ i : Fin ℓ, (-lam.ofLp) i • ∇ (P.toNonlinearProgram.eqCon i) x) -
      (∑ j : Fin m, μ.ofLp j • ∇ (P.toNonlinearProgram.ineqCon j) x) =
      ∇ P.f x + P.jacobianHTranspose x lam + WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp) := by
    simp only [toNonlinearProgram_obj, toNonlinearProgram_eqCon,
      gradient_toNonlinearProgram_ineqCon, Pi.neg_apply, neg_smul, smul_neg,
      Finset.sum_neg_distrib, sub_neg_eq_add, jacobianHTranspose_def, P.toLp_transpose_mulVec]
  exact hvec ▸ hgrad

/-- Explicit gradient expansion `∇_x L(x, λ, μ) = ∇f(x) + ∇h(x)ᵀ λ + Aᵀ μ`. -/
theorem lagrangianGradX_eq (P : NLProblem n ℓ m) {x : EuclideanSpace ℝ (Fin n)}
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    P.lagrangianGradX x lam μ =
      ∇ P.f x + P.jacobianHTranspose x lam + WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp) :=
  (P.hasGradientAt_lagrangian lam μ hf hh).gradient

/-- Explicit sum expansion of `P.lagrangianGradX`. -/
theorem lagrangianGradX_eq_sum (P : NLProblem n ℓ m) {x : EuclideanSpace ℝ (Fin n)}
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    P.lagrangianGradX x lam μ =
      ∇ P.f x + (∑ i : Fin ℓ, lam i • ∇ (P.hComp i) x) + WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp) :=
  P.lagrangianGradX_eq lam μ hf hh

/-- `C^k` regularity of `y ↦ P.lagrangian y lam μ` at `x`. -/
theorem contDiffAt_lagrangian {k : WithTop ℕ∞} (P : NLProblem n ℓ m)
    {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin ℓ))
    (μ : EuclideanSpace ℝ (Fin m)) (hf : ContDiffAt ℝ k P.f x) (hh : ContDiffAt ℝ k P.h x) :
    ContDiffAt ℝ k (fun y ↦ P.lagrangian y lam μ) x := by
  have heq : (fun y ↦ P.lagrangian y lam μ) =
      fun y ↦ P.toNonlinearProgram.lagrangian y (-lam.ofLp) μ.ofLp :=
    funext fun y ↦ P.lagrangian_eq_toNonlinearProgram y lam μ
  rw [heq]
  exact P.toNonlinearProgram.contDiffAt_lagrangian (-lam.ofLp) μ.ofLp hf
    ((P.contDiffAt_h_iff).1 hh) (fun j ↦ (P.contDiff_r_comp j (k := k)).neg.contDiffAt)

/-- The augmented Lagrangian `L_q(x, λ) := f(x) + ⟪λ, h(x)⟫ + q ‖h(x)‖²`. -/
def augLagrangian (P : NLProblem n ℓ m) (q : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) : ℝ :=
  P.f x + ⟪lam, P.h x⟫_ℝ + q * ‖P.h x‖ ^ 2

/-- Definitional unfolding of `NLProblem.augLagrangian`. -/
theorem augLagrangian_def (P : NLProblem n ℓ m) (q : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) :
    P.augLagrangian q x lam = P.f x + ⟪lam, P.h x⟫_ℝ + q * ‖P.h x‖ ^ 2 := rfl

@[simp, grind =] theorem augLagrangian_apply (P : NLProblem n ℓ m) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin ℓ)) :
    P.augLagrangian q x lam = P.f x + ⟪lam, P.h x⟫_ℝ + q * ‖P.h x‖ ^ 2 := rfl

/-- Helper: Fréchet gradient of `y ↦ ‖P.h y - c‖ ^ 2` is `2 • ∇h(x)ᵀ (P.h x - c)`. -/
private lemma hasGradientAt_norm_h_sub_sq (P : NLProblem n ℓ m) {x : EuclideanSpace ℝ (Fin n)}
    (hh : DifferentiableAt ℝ P.h x) (c : EuclideanSpace ℝ (Fin ℓ)) :
    HasGradientAt (fun y ↦ ‖P.h y - c‖ ^ 2)
      (P.jacobianHTranspose x ((2 : ℝ) • (P.h x - c))) x := by
  have heq : (fun y ↦ ‖P.h y - c‖ ^ 2) = fun y ↦ ∑ i : Fin ℓ, (P.hComp i y - c i) ^ 2 := by
    ext y
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [PiLp.sub_apply, hComp_apply, Real.norm_eq_abs, sq_abs]
  rw [heq]
  have hhComp : ∀ i, DifferentiableAt ℝ (P.hComp i) x := (P.differentiableAt_h_iff).1 hh
  have hterm : ∀ i : Fin ℓ, HasFDerivAt (fun y ↦ (P.hComp i y - c i) ^ 2)
      ((2 * (P.h x i - c i)) • fderiv ℝ (P.hComp i) x) x := fun i ↦ by
    have hsub : HasFDerivAt (fun y ↦ P.hComp i y - c i) (fderiv ℝ (P.hComp i) x) x :=
      (hhComp i).hasFDerivAt.sub_const (c i)
    have hpow := hsub.pow 2
    simpa [pow_one, mul_comm, mul_smul, hComp_apply] using hpow
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hterm i)
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (P.jacobianHTranspose x ((2 : ℝ) • (P.h x - c))) =
      ∑ i : Fin ℓ, (2 * (P.h x i - c i)) • fderiv ℝ (P.hComp i) x := by
    rw [jacobianHTranspose_def, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    simp [gradient]
  exact hlin.symm ▸ hsum

/-- `HasGradientAt` rule for the augmented Lagrangian `y ↦ L_q(y, λ)` at `x`. -/
theorem hasGradientAt_augLagrangian (P : NLProblem n ℓ m) (q : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin ℓ))
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    HasGradientAt (fun y ↦ P.augLagrangian q y lam)
      (∇ P.f x + P.jacobianHTranspose x (lam + (2 * q) • P.h x)) x := by
  have hlag0 : HasGradientAt (fun y ↦ P.f y + ⟪lam, P.h y⟫_ℝ)
      (∇ P.f x + P.jacobianHTranspose x lam) x := by
    have h0 := P.hasGradientAt_lagrangian lam 0 hf hh
    simpa [lagrangian_apply, Matrix.mulVec_zero, WithLp.toLp_zero] using h0
  have hpen : HasGradientAt (fun y ↦ q * ‖P.h y‖ ^ 2)
      (q • P.jacobianHTranspose x ((2 : ℝ) • P.h x)) x := by
    have hsq := P.hasGradientAt_norm_h_sub_sq hh 0
    simp only [sub_zero] at hsq
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hasGradientAt_iff_hasFDerivAt.1 hsq).const_mul q
  have hsum : HasGradientAt (fun y ↦ P.augLagrangian q y lam)
      ((∇ P.f x + P.jacobianHTranspose x lam) +
        q • P.jacobianHTranspose x ((2 : ℝ) • P.h x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hasGradientAt_iff_hasFDerivAt.1 hlag0).fun_add (hasGradientAt_iff_hasFDerivAt.1 hpen)
  have hvec : (∇ P.f x + P.jacobianHTranspose x lam) +
      q • P.jacobianHTranspose x ((2 : ℝ) • P.h x) =
      ∇ P.f x + P.jacobianHTranspose x (lam + (2 * q) • P.h x) := by
    rw [P.jacobianHTranspose_add, ← P.jacobianHTranspose_smul, smul_smul, add_assoc, mul_comm q 2]
  exact hvec ▸ hsum

/-- Explicit gradient formula for the augmented Lagrangian `y ↦ L_q(y, λ)`. -/
theorem gradient_augLagrangian (P : NLProblem n ℓ m) (q : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (lam : EuclideanSpace ℝ (Fin ℓ)) (hf : DifferentiableAt ℝ P.f x)
    (hh : DifferentiableAt ℝ P.h x) :
    ∇ (fun y ↦ P.augLagrangian q y lam) x =
      ∇ P.f x + P.jacobianHTranspose x (lam + (2 * q) • P.h x) :=
  (P.hasGradientAt_augLagrangian q lam hf hh).gradient

/-- Bridge relating the Lagrangian gradient at the updated multiplier `λ + 2 q h(x)` to the
augmented Lagrangian gradient:
`∇_x L(x, λ + 2 q h(x), μ) = ∇_x L_q(x, λ) + Aᵀ μ`. -/
theorem lagrangianGradX_add_smul_h (P : NLProblem n ℓ m) (q : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    P.lagrangianGradX x (lam + (2 * q) • P.h x) μ =
      ∇ (fun y ↦ P.augLagrangian q y lam) x + WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp) := by
  rw [P.lagrangianGradX_eq _ μ hf hh, P.gradient_augLagrangian q lam hf hh]

/-- The penalized Lagrangian used in the Phase 2 multiplier step:
`L_p^i(z, ν) := f(z) + ⟪ν, h(z)⟫ + p ‖h(z) - h(zBase)‖²`. -/
def penalizedLagrangian (P : NLProblem n ℓ m) (p : ℝ)
    (zBase z : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin ℓ)) : ℝ :=
  P.f z + ⟪ν, P.h z⟫_ℝ + p * ‖P.h z - P.h zBase‖ ^ 2

/-- Definitional unfolding of `NLProblem.penalizedLagrangian`. -/
theorem penalizedLagrangian_def (P : NLProblem n ℓ m) (p : ℝ)
    (zBase z : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin ℓ)) :
    P.penalizedLagrangian p zBase z ν = P.f z + ⟪ν, P.h z⟫_ℝ + p * ‖P.h z - P.h zBase‖ ^ 2 := rfl

@[simp, grind =] theorem penalizedLagrangian_apply (P : NLProblem n ℓ m) (p : ℝ)
    (zBase z : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin ℓ)) :
    P.penalizedLagrangian p zBase z ν = P.f z + ⟪ν, P.h z⟫_ℝ + p * ‖P.h z - P.h zBase‖ ^ 2 := rfl

theorem penalizedLagrangian_self (P : NLProblem n ℓ m) (p : ℝ)
    (zBase : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin ℓ)) :
    P.penalizedLagrangian p zBase zBase ν = P.f zBase + ⟪ν, P.h zBase⟫_ℝ := by
  simp [penalizedLagrangian_apply]

/-- `HasGradientAt` rule for the penalized Lagrangian `y ↦ L_p^i(y, ν)` at `z`. -/
theorem hasGradientAt_penalizedLagrangian (P : NLProblem n ℓ m) (p : ℝ)
    (zBase : EuclideanSpace ℝ (Fin n)) {z : EuclideanSpace ℝ (Fin n)}
    (ν : EuclideanSpace ℝ (Fin ℓ)) (hf : DifferentiableAt ℝ P.f z)
    (hh : DifferentiableAt ℝ P.h z) :
    HasGradientAt (fun y ↦ P.penalizedLagrangian p zBase y ν)
      (∇ P.f z + P.jacobianHTranspose z (ν + (2 * p) • (P.h z - P.h zBase))) z := by
  have hlag0 : HasGradientAt (fun y ↦ P.f y + ⟪ν, P.h y⟫_ℝ)
      (∇ P.f z + P.jacobianHTranspose z ν) z := by
    have h0 := P.hasGradientAt_lagrangian ν 0 hf hh
    simpa [lagrangian_apply, Matrix.mulVec_zero, WithLp.toLp_zero] using h0
  have hpen : HasGradientAt (fun y ↦ p * ‖P.h y - P.h zBase‖ ^ 2)
      (p • P.jacobianHTranspose z ((2 : ℝ) • (P.h z - P.h zBase))) z := by
    have hsq := P.hasGradientAt_norm_h_sub_sq hh (P.h zBase)
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hasGradientAt_iff_hasFDerivAt.1 hsq).const_mul p
  have hsum : HasGradientAt (fun y ↦ P.penalizedLagrangian p zBase y ν)
      ((∇ P.f z + P.jacobianHTranspose z ν) +
        p • P.jacobianHTranspose z ((2 : ℝ) • (P.h z - P.h zBase))) z := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact (hasGradientAt_iff_hasFDerivAt.1 hlag0).fun_add (hasGradientAt_iff_hasFDerivAt.1 hpen)
  have hvec : (∇ P.f z + P.jacobianHTranspose z ν) +
      p • P.jacobianHTranspose z ((2 : ℝ) • (P.h z - P.h zBase)) =
      ∇ P.f z + P.jacobianHTranspose z (ν + (2 * p) • (P.h z - P.h zBase)) := by
    rw [P.jacobianHTranspose_add, ← P.jacobianHTranspose_smul, smul_smul, add_assoc, mul_comm p 2]
  exact hvec ▸ hsum

/-- Explicit gradient formula for the penalized Lagrangian `y ↦ L_p^i(y, ν)` at `z`. -/
theorem gradient_penalizedLagrangian (P : NLProblem n ℓ m) (p : ℝ)
    (zBase : EuclideanSpace ℝ (Fin n)) {z : EuclideanSpace ℝ (Fin n)}
    (ν : EuclideanSpace ℝ (Fin ℓ)) (hf : DifferentiableAt ℝ P.f z)
    (hh : DifferentiableAt ℝ P.h z) :
    ∇ (fun y ↦ P.penalizedLagrangian p zBase y ν) z =
      ∇ P.f z + P.jacobianHTranspose z (ν + (2 * p) • (P.h z - P.h zBase)) :=
  (P.hasGradientAt_penalizedLagrangian p zBase ν hf hh).gradient

/-- At the base point `zBase`, the penalty gradient vanishes:
`∇_z L_p^i(zBase, ν) = ∇f(zBase) + ∇h(zBase)ᵀ ν`. -/
theorem gradient_penalizedLagrangian_self (P : NLProblem n ℓ m) (p : ℝ)
    {zBase : EuclideanSpace ℝ (Fin n)} (ν : EuclideanSpace ℝ (Fin ℓ))
    (hf : DifferentiableAt ℝ P.f zBase) (hh : DifferentiableAt ℝ P.h zBase) :
    ∇ (fun y ↦ P.penalizedLagrangian p zBase y ν) zBase =
      ∇ P.f zBase + P.jacobianHTranspose zBase ν := by
  rw [P.gradient_penalizedLagrangian p zBase ν hf hh]
  simp

/-! ### 4. LICQ, KKT Conditions, Strict Complementarity, and SOSC -/

/-- The **Linear Independence Constraint Qualification (LICQ)** at `x`: the equality constraint
gradients `∇h_i(x)` and the active inequality rows `a_j` (`j ∈ P.activeSet x`) are linearly
independent over `ℝ`. -/
def HasLICQ (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  LinearIndependent ℝ
    (Sum.elim (fun i : Fin ℓ ↦ ∇ (P.hComp i) x)
      (fun j : {j : Fin m // j ∈ P.activeSet x} ↦ P.row j.1))

theorem hasLICQ_def (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) :
    P.HasLICQ x = LinearIndependent ℝ
      (Sum.elim (fun i : Fin ℓ ↦ ∇ (P.hComp i) x)
        (fun j : {j : Fin m // j ∈ P.activeSet x} ↦ P.row j.1)) := rfl

@[simp, grind =] theorem hasLICQ_iff (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) :
    P.HasLICQ x ↔ LinearIndependent ℝ
      (Sum.elim (fun i : Fin ℓ ↦ ∇ (P.hComp i) x)
        (fun j : {j : Fin m // j ∈ P.activeSet x} ↦ P.row j.1)) := Iff.rfl

/-- Agreement between `P.HasLICQ x` and `P.toNonlinearProgram.HasLICQ x`. -/
theorem toNonlinearProgram_hasLICQ_iff (P : NLProblem n ℓ m)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.toNonlinearProgram.HasLICQ x ↔ P.HasLICQ x := by
  classical
  rw [P.toNonlinearProgram.hasLICQ_iff_gradient, hasLICQ_iff, Fintype.linearIndependent_iff,
    Fintype.linearIndependent_iff]
  let eA : {j : Fin m // P.toNonlinearProgram.ineqCon j x = 0} ≃
      {j : Fin m // j ∈ P.activeSet x} :=
    { toFun := fun j ↦ ⟨j.1, neg_eq_zero.1 j.2⟩
      invFun := fun j ↦ ⟨j.1, by rw [toNonlinearProgram_ineqCon, j.2, neg_zero]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  constructor
  · intro h c hc
    let c' : Fin ℓ ⊕ {j : Fin m // P.toNonlinearProgram.ineqCon j x = 0} → ℝ :=
      Sum.elim (fun i ↦ c (Sum.inl i)) (fun j ↦ -c (Sum.inr (eA j)))
    have hc' : ∑ k, c' k • Sum.elim (fun i ↦ ∇ (P.toNonlinearProgram.eqCon i) x)
        (fun j ↦ ∇ (P.toNonlinearProgram.ineqCon j.1) x) k = 0 := by
      rw [Fintype.sum_sum_type] at hc ⊢
      simp only [c', Sum.elim_inl, Sum.elim_inr, toNonlinearProgram_eqCon,
        gradient_toNonlinearProgram_ineqCon, neg_smul, smul_neg, neg_neg]
      rw [← hc]; congr 1; exact Fintype.sum_equiv eA _ _ fun _ ↦ rfl
    have hz := h c' hc'
    rintro (i | j)
    · exact hz (Sum.inl i)
    · have h0 := neg_eq_zero.1 (hz (Sum.inr (eA.symm j)))
      change c (Sum.inr (eA (eA.symm j))) = 0 at h0
      rwa [eA.apply_symm_apply] at h0
  · intro h c hc
    let c' : Fin ℓ ⊕ {j : Fin m // j ∈ P.activeSet x} → ℝ :=
      Sum.elim (fun i ↦ c (Sum.inl i)) (fun j ↦ -c (Sum.inr (eA.symm j)))
    have hc' : ∑ k, c' k • Sum.elim (fun i ↦ ∇ (P.hComp i) x)
        (fun j : {j : Fin m // j ∈ P.activeSet x} ↦ P.row j.1) k = 0 := by
      rw [Fintype.sum_sum_type] at hc ⊢
      simp only [c', Sum.elim_inl, Sum.elim_inr, neg_smul]
      simp only [Sum.elim_inl, Sum.elim_inr, toNonlinearProgram_eqCon,
        gradient_toNonlinearProgram_ineqCon, smul_neg] at hc
      rw [← hc]; congr 1; exact Fintype.sum_equiv eA.symm _ _ fun _ ↦ rfl
    have hz := h c' hc'
    rintro (i | j)
    · exact hz (Sum.inl i)
    · have h0 := neg_eq_zero.1 (hz (Sum.inr (eA j)))
      change c (Sum.inr (eA.symm (eA j))) = 0 at h0
      rwa [eA.symm_apply_apply] at h0

/-- Multiplier vanishing characterization of `P.HasLICQ x`. -/
theorem hasLICQ_iff_forall_eq_zero (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) :
    P.HasLICQ x ↔ ∀ (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)),
      (∀ j, j ∉ P.activeSet x → μ j = 0) →
      P.jacobianHTranspose x lam + WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp) = 0 →
      lam = 0 ∧ μ = 0 := by
  have hinner_eq : ∀ j : Fin m, innerSL ℝ (P.row j) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (P.row j) := fun _ ↦ rfl
  rw [← P.toNonlinearProgram_hasLICQ_iff, P.toNonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
  constructor
  · intro h lam μ hsupp hsum
    have hdual : (∑ i : Fin ℓ, lam.ofLp i • fderiv ℝ (P.toNonlinearProgram.eqCon i) x) +
        (∑ j : Fin m, (-μ.ofLp) j • fderiv ℝ (P.toNonlinearProgram.ineqCon j) x) = 0 := by
      have hmap : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (P.jacobianHTranspose x lam + WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp)) = 0 := by
        rw [hsum, map_zero]
      rw [jacobianHTranspose_def, P.toLp_transpose_mulVec, map_add, map_sum, map_sum] at hmap
      convert hmap using 2
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul]; simp [gradient]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, fderiv_toNonlinearProgram_ineqCon, hinner_eq]; simp
    obtain ⟨hlam, hμ⟩ := h lam.ofLp (-μ.ofLp)
      (fun j hj ↦ by simp [hsupp j (by simpa [toNonlinearProgram_activeSet] using hj)]) hdual
    exact ⟨by ext i; exact congr_fun hlam i, by ext j; exact neg_eq_zero.1 (congr_fun hμ j)⟩
  · intro h lam μ hsupp hsum
    let lamE : EuclideanSpace ℝ (Fin ℓ) := WithLp.toLp 2 lam
    let μE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (-μ)
    have hvec : P.jacobianHTranspose x lamE + WithLp.toLp 2 (P.Aᵀ *ᵥ μE.ofLp) = 0 := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      rw [map_zero, jacobianHTranspose_def, P.toLp_transpose_mulVec, map_add, map_sum, map_sum]
      convert hsum using 2
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul]; simp [lamE, gradient]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, fderiv_toNonlinearProgram_ineqCon, hinner_eq]; simp [μE]
    obtain ⟨hlam, hμ⟩ := h lamE μE
      (fun j hj ↦ by simp [μE, hsupp j (by simpa [toNonlinearProgram_activeSet] using hj)]) hvec
    exact ⟨funext fun i ↦ by simpa [lamE] using congr_arg (fun v ↦ v i) hlam,
      funext fun j ↦ neg_eq_zero.1 (by simpa [μE] using congr_arg (fun v ↦ v j) hμ)⟩

/-- **Openness / persistence of LICQ**: if `P.HasLICQ x` and `∇(P.hComp i)` is continuous at `x`
for all `i`, then `P.HasLICQ y` holds for all `y` in a neighborhood of `x`. -/
theorem HasLICQ.eventually_of_continuousAt_gradient {P : NLProblem n ℓ m}
    {x : EuclideanSpace ℝ (Fin n)} (hlicq : P.HasLICQ x)
    (hhGrad : ∀ i, ContinuousAt (∇ (P.hComp i)) x) :
    ∀ᶠ y in 𝓝 x, P.HasLICQ y := by
  have hderiv : ∀ i, ContinuousAt (fderiv ℝ (P.toNonlinearProgram.eqCon i)) x := fun i ↦ by
    have heq : fderiv ℝ (P.hComp i) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) ∘ (∇ (P.hComp i)) := by
      ext y v; simp [gradient]
    rw [toNonlinearProgram_eqCon, heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.continuousAt.comp
      (hhGrad i)
  have hineqD : ∀ j, ContinuousAt (fderiv ℝ (P.toNonlinearProgram.ineqCon j)) x := fun j ↦ by
    have heq : fderiv ℝ (P.toNonlinearProgram.ineqCon j) = fun _ ↦ -innerSL ℝ (P.row j) :=
      funext fun y ↦ P.fderiv_toNonlinearProgram_ineqCon j y
    rw [heq]; exact continuousAt_const
  have hopen := ((P.toNonlinearProgram_hasLICQ_iff x).2 hlicq).eventually_of_continuousAt_fderiv
    (fun j ↦ ((P.contDiff_r_comp j (k := 0)).continuous.neg).continuousAt) hderiv hineqD
  simpa only [toNonlinearProgram_hasLICQ_iff] using hopen

/-- **Uniform coercivity (singular-value lower bound) under LICQ**: if `P.HasLICQ xStar` and
`∇(P.hComp i)` is continuous at `xStar`, then there exist `M > 0` and a neighborhood `U ∈ 𝓝 xStar`
such that for all `x ∈ U`, `lam`, and `μ` supported on `P.activeSet xStar`,
`‖lam‖ + ‖μ‖ ≤ M * ‖P.jacobianHTranspose x lam + WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp)‖`. -/
theorem HasLICQ.exists_uniform_coercivity {P : NLProblem n ℓ m}
    {xStar : EuclideanSpace ℝ (Fin n)} (hlicq : P.HasLICQ xStar)
    (hhGrad : ∀ i, ContinuousAt (∇ (P.hComp i)) xStar) :
    ∃ M > 0, ∃ U ∈ 𝓝 xStar, ∀ x ∈ U, ∀ (lam : EuclideanSpace ℝ (Fin ℓ))
      (μ : EuclideanSpace ℝ (Fin m)), (∀ j, j ∉ P.activeSet xStar → μ j = 0) →
      ‖lam‖ + ‖μ‖ ≤
        M * ‖P.jacobianHTranspose x lam + WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp)‖ := by
  classical
  let A := {j : Fin m // j ∈ P.activeSet xStar}
  let V := EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ A
  let embed : EuclideanSpace ℝ A → EuclideanSpace ℝ (Fin m) := fun ν ↦
    WithLp.toLp 2 fun j ↦ if hj : j ∈ P.activeSet xStar then ν ⟨j, hj⟩ else 0
  let T : EuclideanSpace ℝ (Fin n) → V →L[ℝ] EuclideanSpace ℝ (Fin n) := fun x ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ P.jacobianHTranspose x v.1 + WithLp.toLp 2 (P.Aᵀ *ᵥ (embed v.2).ofLp)
        map_add' := fun v₁ v₂ ↦ by
          have hembed : embed (v₁.2 + v₂.2) = embed v₁.2 + embed v₂.2 := by
            ext j; by_cases hj : j ∈ P.activeSet xStar <;> simp [embed, hj]
          rw [Prod.fst_add, Prod.snd_add, P.jacobianHTranspose_add, hembed,
            WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]; abel
        map_smul' := fun c v ↦ by
          have hembed : embed (c • v.2) = c • embed v.2 := by
            ext j; by_cases hj : j ∈ P.activeSet xStar <;> simp [embed, hj]
          rw [Prod.smul_fst, Prod.smul_snd, P.jacobianHTranspose_smul, hembed,
            WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, smul_add, RingHom.id_apply] }
  have hker : LinearMap.ker (T xStar).toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro ⟨lam, ν⟩ hv
    obtain ⟨hlam, hμ⟩ := (P.hasLICQ_iff_forall_eq_zero xStar).1 hlicq lam (embed ν)
      (fun j hj ↦ by simp [embed, hj]) hv
    ext i
    · exact congr_arg (fun w ↦ w i) hlam
    · simpa [embed, i.2] using congr_arg (fun w ↦ w i.1) hμ
  obtain ⟨K, hKpos, hK⟩ := LinearMap.exists_antilipschitzWith (T xStar).toLinearMap hker
  have hKR : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.2 hKpos
  let δ : ℝ := (2 * (K : ℝ))⁻¹
  have hδ : 0 < δ := inv_pos.2 (by positivity)
  have hbound_xStar : ∀ v : V, ‖v‖ ≤ (K : ℝ) * ‖T xStar v‖ := fun v ↦ by
    simpa [dist_eq_norm, map_zero] using hK.le_mul_dist v 0
  have hdiff_cont : ∀ᶠ x in 𝓝 xStar, ‖T x - T xStar‖ ≤ δ := by
    have hgrad_ev : ∀ᶠ x in 𝓝 xStar,
        ∀ i : Fin ℓ, ‖∇ (P.hComp i) x - ∇ (P.hComp i) xStar‖ ≤ δ / (ℓ + 1 : ℝ) :=
      Filter.eventually_all.2 fun i ↦ by
        have hpos : (0 : ℝ) < δ / (ℓ + 1 : ℝ) := by positivity
        have hmem : Iic (δ / (ℓ + 1 : ℝ)) ∈
            𝓝 ‖∇ (P.hComp i) xStar - ∇ (P.hComp i) xStar‖ := by
          rw [sub_self, norm_zero]
          exact mem_of_superset (Iio_mem_nhds hpos) fun _ h ↦ h.le
        exact ((hhGrad i).sub continuousAt_const).norm.eventually hmem
    filter_upwards [hgrad_ev] with x hx
    refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun v ↦ ?_
    have hsub : (T x - T xStar) v =
        ∑ i : Fin ℓ, v.1 i • (∇ (P.hComp i) x - ∇ (P.hComp i) xStar) := by
      change (P.jacobianHTranspose x v.1 + WithLp.toLp 2 (P.Aᵀ *ᵥ (embed v.2).ofLp)) -
          (P.jacobianHTranspose xStar v.1 + WithLp.toLp 2 (P.Aᵀ *ᵥ (embed v.2).ofLp)) = _
      rw [add_sub_add_right_eq_sub, jacobianHTranspose_def, jacobianHTranspose_def,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
    rw [hsub]
    calc
      ‖∑ i : Fin ℓ, v.1 i • (∇ (P.hComp i) x - ∇ (P.hComp i) xStar)‖
          ≤ ∑ i : Fin ℓ, ‖v.1 i • (∇ (P.hComp i) x - ∇ (P.hComp i) xStar)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin ℓ, ‖v‖ * (δ / (ℓ + 1 : ℝ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            have hvi : |v.1 i| ≤ ‖v‖ :=
              (Real.norm_eq_abs (v.1 i) ▸ PiLp.norm_apply_le v.1 i).trans (norm_fst_le v)
            exact mul_le_mul hvi (hx i) (norm_nonneg _) (norm_nonneg v)
      _ = ((ℓ : ℝ) / ((ℓ : ℝ) + 1)) * (δ * ‖v‖) := by simp; ring
      _ ≤ δ * ‖v‖ :=
            mul_le_of_le_one_left (mul_nonneg hδ.le (norm_nonneg v))
              ((div_le_one (by positivity)).2 (by linarith))
  refine ⟨4 * (K : ℝ), by positivity, {x | ‖T x - T xStar‖ ≤ δ}, hdiff_cont, ?_⟩
  intro x hx lam μ hsupp
  have hx' : ‖T x - T xStar‖ ≤ δ := hx
  let ν : EuclideanSpace ℝ A := WithLp.toLp 2 fun j ↦ μ j.1
  let v : V := (lam, ν)
  have hembed_eq : embed ν = μ := by
    ext j; by_cases hj : j ∈ P.activeSet xStar <;> simp [embed, ν, hj, hsupp]
  have hnorm_ν : ‖ν‖ = ‖μ‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ j ∈ P.activeSet xStar)]
    have hinact : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j ∉ P.activeSet xStar),
        ‖μ j‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [hsupp j (Finset.mem_filter.1 hj).2]
    rw [hinact, add_zero]
    exact (Finset.sum_subtype (Finset.univ.filter (fun j : Fin m ↦ j ∈ P.activeSet xStar))
      (p := fun j : Fin m ↦ j ∈ P.activeSet xStar) (fun _ ↦ by simp)
      (fun j ↦ ‖μ j‖ ^ 2)).symm
  have hTv : T x v = P.jacobianHTranspose x lam + WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp) := by
    change P.jacobianHTranspose x lam + WithLp.toLp 2 (P.Aᵀ *ᵥ (embed ν).ofLp) = _
    rw [hembed_eq]
  have htri : ‖T xStar v‖ ≤ ‖T x v‖ + δ * ‖v‖ := by
    calc
      ‖T xStar v‖ = ‖T x v - (T x - T xStar) v‖ := by simp only [sub_apply, sub_sub_cancel]
      _ ≤ ‖T x v‖ + ‖(T x - T xStar) v‖ := norm_sub_le _ _
      _ ≤ ‖T x v‖ + ‖T x - T xStar‖ * ‖v‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖T x v‖ + δ * ‖v‖ := by gcongr
  have hKδ : (K : ℝ) * δ = 1 / 2 := by dsimp only [δ]; field_simp [hKR.ne']
  have h1 : ‖v‖ ≤ (K : ℝ) * ‖T x v‖ + (1 / 2 : ℝ) * ‖v‖ := by
    calc
      ‖v‖ ≤ (K : ℝ) * ‖T xStar v‖ := hbound_xStar v
      _ ≤ (K : ℝ) * (‖T x v‖ + δ * ‖v‖) := mul_le_mul_of_nonneg_left htri hKR.le
      _ = (K : ℝ) * ‖T x v‖ + ((K : ℝ) * δ) * ‖v‖ := by ring
      _ = (K : ℝ) * ‖T x v‖ + (1 / 2 : ℝ) * ‖v‖ := by rw [hKδ]
  have hsum_le : ‖lam‖ + ‖μ‖ ≤ 2 * ‖v‖ := by
    linarith [norm_fst_le v, hnorm_ν ▸ norm_snd_le v]
  rw [← hTv]; linarith

/-- The Karush–Kuhn–Tucker (KKT) first-order optimality conditions at `(x, λ, μ)`:
stationarity `∇_x L(x, λ, μ) = 0`, equality feasibility `h(x) = 0`, polyhedral feasibility
`x ∈ Ω`, dual nonnegativity `0 ≤ μ`, and complementary slackness `r_i(x) μ_i = 0`. -/
def IsKKT (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) : Prop :=
  P.lagrangianGradX x lam μ = 0 ∧ P.h x = 0 ∧ x ∈ P.omega ∧
    (∀ i, 0 ≤ μ i) ∧ (∀ i, P.r x i * μ i = 0)

theorem isKKT_def (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    P.IsKKT x lam μ = (P.lagrangianGradX x lam μ = 0 ∧ P.h x = 0 ∧ x ∈ P.omega ∧
      (∀ i, 0 ≤ μ i) ∧ (∀ i, P.r x i * μ i = 0)) := rfl

@[simp, grind =] theorem isKKT_iff (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    P.IsKKT x lam μ ↔ P.lagrangianGradX x lam μ = 0 ∧ P.h x = 0 ∧ x ∈ P.omega ∧
      (∀ i, 0 ≤ μ i) ∧ (∀ i, P.r x i * μ i = 0) := Iff.rfl

/-- Equivalence between `P.IsKKT x lam μ` and `P.toNonlinearProgram.IsKKTPoint x (-lam) μ` under
differentiability of `f` and `h` at `x`. -/
theorem isKKT_iff_toNonlinearProgram (P : NLProblem n ℓ m) {x : EuclideanSpace ℝ (Fin n)}
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    P.IsKKT x lam μ ↔ P.toNonlinearProgram.IsKKTPoint x (-lam.ofLp) μ.ofLp := by
  have hlag : ∇ (fun y ↦ P.toNonlinearProgram.lagrangian y (-lam.ofLp) μ.ofLp) x =
      P.lagrangianGradX x lam μ := by
    have heq : (fun y ↦ P.toNonlinearProgram.lagrangian y (-lam.ofLp) μ.ofLp) =
        fun y ↦ P.lagrangian y lam μ :=
      funext fun y ↦ (P.lagrangian_eq_toNonlinearProgram y lam μ).symm
    rw [heq, lagrangianGradX_def]
  rw [P.toNonlinearProgram.isKKTPoint_iff_gradient_lagrangian (-lam.ofLp) μ.ofLp hf
    ((P.differentiableAt_h_iff).1 hh) (fun j ↦ (P.differentiableAt_r_comp j x).neg),
    toNonlinearProgram_isFeasible_iff, mem_feasibleSet_iff, hlag, isKKT_iff]
  have hcs : (∀ i : Fin m, P.r x i * μ i = 0) ↔
      ∀ j : Fin m, μ.ofLp j * P.toNonlinearProgram.ineqCon j x = 0 :=
    forall_congr' fun j ↦ by
      rw [toNonlinearProgram_ineqCon, mul_neg, neg_eq_zero, mul_comm]
  rw [hcs]; tauto

/-- **KKT first-order necessity under LICQ**: if `xStar ∈ P.feasibleSet` is a local minimizer of
`P.f` on `P.feasibleSet`, `f` is differentiable at `xStar`, `h` is $C^1$ at `xStar`, and
`P.HasLICQ xStar`, then there exist KKT multipliers `(lamStar, μStar)` with
`P.IsKKT xStar lamStar μStar`. -/
theorem exists_isKKT_of_isLocalMinOn_hasLICQ (P : NLProblem n ℓ m)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : xStar ∈ P.feasibleSet)
    (hmin : IsLocalMinOn P.f P.feasibleSet xStar)
    (hf : DifferentiableAt ℝ P.f xStar) (hh : ContDiffAt ℝ 1 P.h xStar)
    (hlicq : P.HasLICQ xStar) :
    ∃ (lamStar : EuclideanSpace ℝ (Fin ℓ)) (μStar : EuclideanSpace ℝ (Fin m)),
      P.IsKKT xStar lamStar μStar := by
  obtain ⟨μEq, lamIneq, hkkt⟩ :=
    P.toNonlinearProgram.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
      ((P.toNonlinearProgram_isFeasible_iff).2 hx)
      (by simpa [toNonlinearProgram_feasibleSet] using hmin)
      hf ((P.contDiffAt_h_iff).1 hh)
      (fun j ↦ (P.contDiff_r_comp j (k := 1)).neg.contDiffAt)
      ((P.toNonlinearProgram_hasLICQ_iff xStar).2 hlicq)
  refine ⟨WithLp.toLp 2 (-μEq), WithLp.toLp 2 lamIneq, ?_⟩
  rw [P.isKKT_iff_toNonlinearProgram _ _ hf (hh.differentiableAt one_ne_zero)]
  simpa using hkkt

/-- The set of all KKT multiplier pairs `(λ, μ)` associated with `x`. -/
def kktMultipliers (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m)) :=
  {p | P.IsKKT x p.1 p.2}

theorem kktMultipliers_def (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) :
    P.kktMultipliers x = {p | P.IsKKT x p.1 p.2} := rfl

@[simp, grind =] theorem mem_kktMultipliers_iff (P : NLProblem n ℓ m)
    {x : EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m)} :
    p ∈ P.kktMultipliers x ↔ P.IsKKT x p.1 p.2 := Iff.rfl

/-- When `f` and `h` are differentiable at `x`, the set `P.kktMultipliers x` is a convex
polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_kktMultipliers (P : NLProblem n ℓ m) {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    TauCeti.IsConvexPolyhedron (P.kktMultipliers x) := by
  by_cases hfeas : x ∈ P.feasibleSet
  · let E := EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m)
    let Lgrad : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun p ↦ P.jacobianHTranspose x p.1 + WithLp.toLp 2 (P.Aᵀ *ᵥ p.2.ofLp)
          map_add' := fun p q ↦ by
            rw [Prod.fst_add, Prod.snd_add, P.jacobianHTranspose_add, WithLp.ofLp_add,
              Matrix.mulVec_add, WithLp.toLp_add]; abel
          map_smul' := fun c p ↦ by
            rw [Prod.smul_fst, Prod.smul_snd, P.jacobianHTranspose_smul, WithLp.ofLp_smul,
              Matrix.mulVec_smul, WithLp.toLp_smul, smul_add, RingHom.id_apply] }
    let gGrad : Fin n ⊕ Fin n → (E →ᴬ[ℝ] ℝ) :=
      Sum.elim
        (fun k ↦ ((EuclideanSpace.proj k).comp Lgrad).toContinuousAffineMap +
          ContinuousAffineMap.const ℝ E ((∇ P.f x) k))
        (fun k ↦ ContinuousAffineMap.const ℝ E (-(∇ P.f x) k) -
          ((EuclideanSpace.proj k).comp Lgrad).toContinuousAffineMap)
    let coordMu (i : Fin m) : E →ᴬ[ℝ] ℝ :=
      ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ _ _)).toContinuousAffineMap
    let gIneq : Fin m ⊕ (Fin m ⊕ Fin m) → (E →ᴬ[ℝ] ℝ) :=
      Sum.elim (fun i ↦ -coordMu i)
        (Sum.elim (fun i ↦ P.r x i • coordMu i) (fun i ↦ (-P.r x i) • coordMu i))
    have hgrad_poly : TauCeti.IsConvexPolyhedron {p : E | Lgrad p + ∇ P.f x = 0} := by
      convert TauCeti.isConvexPolyhedron_setOf_forall gGrad using 1
      ext ⟨lam, μ⟩
      simp only [Set.mem_ofPred_eq, Sum.forall, gGrad, Sum.elim_inl, Sum.elim_inr]
      change Lgrad (lam, μ) + ∇ P.f x = 0 ↔
        (∀ k : Fin n, (Lgrad (lam, μ)) k + (∇ P.f x) k ≤ 0) ∧
        (∀ k : Fin n, -(∇ P.f x) k - (Lgrad (lam, μ)) k ≤ 0)
      constructor
      · intro h
        refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;>
          have hk := congr_arg (fun w ↦ w k) h <;>
          simp only [PiLp.add_apply, PiLp.zero_apply] at hk <;> linarith
      · rintro ⟨ha, hb⟩
        ext k; simp only [PiLp.add_apply, PiLp.zero_apply]; linarith [ha k, hb k]
    have hineq_poly : TauCeti.IsConvexPolyhedron
        {p : E | (∀ i, 0 ≤ p.2 i) ∧ ∀ i, P.r x i * p.2 i = 0} := by
      convert TauCeti.isConvexPolyhedron_setOf_forall gIneq using 1
      ext ⟨lam, μ⟩
      simp only [Set.mem_ofPred_eq, Sum.forall, gIneq, Sum.elim_inl, Sum.elim_inr]
      change ((∀ i, 0 ≤ μ i) ∧ ∀ i, P.r x i * μ i = 0) ↔
        (∀ i : Fin m, -μ i ≤ 0) ∧
        ((∀ i : Fin m, P.r x i * μ i ≤ 0) ∧ ∀ i : Fin m, (-P.r x i) * μ i ≤ 0)
      refine and_congr (forall_congr' fun _ ↦ by simp) ?_
      exact ⟨fun h ↦ ⟨fun i ↦ (h i).le, fun i ↦ by rw [neg_mul, h i, neg_zero]⟩,
        fun ⟨ha, hb⟩ i ↦ by have hbi := hb i; rw [neg_mul] at hbi; linarith [ha i]⟩
    have heq : P.kktMultipliers x =
        {p : E | Lgrad p + ∇ P.f x = 0} ∩
        {p : E | (∀ i, 0 ≤ p.2 i) ∧ ∀ i, P.r x i * p.2 i = 0} := by
      ext ⟨lam, μ⟩
      change P.IsKKT x lam μ ↔
        (Lgrad (lam, μ) + ∇ P.f x = 0) ∧ (∀ i, 0 ≤ μ i) ∧ ∀ i, P.r x i * μ i = 0
      simp only [isKKT_iff, P.lagrangianGradX_eq lam μ hf hh, hfeas.1, hfeas.2, true_and]
      have hcomm : ∇ P.f x + P.jacobianHTranspose x lam + WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp) =
          Lgrad (lam, μ) + ∇ P.f x := by
        change ∇ P.f x + P.jacobianHTranspose x lam + WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp) =
          (P.jacobianHTranspose x lam + WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp)) + ∇ P.f x
        abel
      rw [hcomm]
    rw [heq]; exact hgrad_poly.inter hineq_poly
  · have hempty : P.kktMultipliers x = ∅ := by
      ext ⟨lam, μ⟩
      simp only [mem_kktMultipliers_iff, isKKT_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hkkt ↦ hfeas ⟨hkkt.2.2.1, hkkt.2.1⟩
    rw [hempty]; exact TauCeti.isConvexPolyhedron_empty

/-- Under differentiability of `f` and `h` at `x`, `P.kktMultipliers x` is closed. -/
theorem isClosed_kktMultipliers (P : NLProblem n ℓ m) {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    IsClosed (P.kktMultipliers x) :=
  (P.isConvexPolyhedron_kktMultipliers hf hh).isClosed

/-- Under differentiability of `f` and `h` at `x`, `P.kktMultipliers x` is convex. -/
theorem convex_kktMultipliers (P : NLProblem n ℓ m) {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    Convex ℝ (P.kktMultipliers x) :=
  (P.isConvexPolyhedron_kktMultipliers hf hh).convex

/-- **Strict complementary slackness (SCS)** at `(x, λ, μ)`: `(x, λ, μ)` satisfies the KKT
conditions and for every inequality index `i`, exactly one of `r_i(x)` and `μ_i` is zero. -/
def HasStrictComplementarity (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) : Prop :=
  P.IsKKT x lam μ ∧ ∀ i : Fin m, (P.r x i = 0 ∧ μ i ≠ 0) ∨ (P.r x i ≠ 0 ∧ μ i = 0)

theorem hasStrictComplementarity_def (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    P.HasStrictComplementarity x lam μ =
      (P.IsKKT x lam μ ∧ ∀ i : Fin m, (P.r x i = 0 ∧ μ i ≠ 0) ∨ (P.r x i ≠ 0 ∧ μ i = 0)) := rfl

@[simp, grind =] theorem hasStrictComplementarity_iff (P : NLProblem n ℓ m)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin ℓ))
    (μ : EuclideanSpace ℝ (Fin m)) :
    P.HasStrictComplementarity x lam μ ↔
      P.IsKKT x lam μ ∧ ∀ i : Fin m, (P.r x i = 0 ∧ μ i ≠ 0) ∨ (P.r x i ≠ 0 ∧ μ i = 0) :=
  Iff.rfl

/-- At a KKT point, strict complementarity holds iff `r_i(x) < 0 ∨ 0 < μ_i` for every `i`. -/
theorem hasStrictComplementarity_iff_lt_or_pos (P : NLProblem n ℓ m)
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin ℓ)}
    {μ : EuclideanSpace ℝ (Fin m)} (hkkt : P.IsKKT x lam μ) :
    P.HasStrictComplementarity x lam μ ↔ ∀ i : Fin m, P.r x i < 0 ∨ 0 < μ i := by
  rw [hasStrictComplementarity_iff]
  refine ⟨fun h i ↦ ?_, fun h ↦ ⟨hkkt, fun i ↦ ?_⟩⟩
  · rcases h.2 i with ⟨_, hμne⟩ | ⟨hrne, _⟩
    · exact Or.inr (lt_of_le_of_ne (hkkt.2.2.2.1 i) hμne.symm)
    · exact Or.inl (lt_of_le_of_ne (hkkt.2.2.1 i) hrne)
  · rcases h i with hlt | hpos
    · exact Or.inr ⟨hlt.ne, (mul_eq_zero.1 (hkkt.2.2.2.2 i)).resolve_left hlt.ne⟩
    · exact Or.inl ⟨(mul_eq_zero.1 (hkkt.2.2.2.2 i)).resolve_right hpos.ne', hpos.ne'⟩

/-- At a KKT point, strict complementarity holds iff `-P.r x i ≠ μ i` for every `i`. -/
theorem hasStrictComplementarity_iff_neg_r_ne_mu (P : NLProblem n ℓ m)
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin ℓ)}
    {μ : EuclideanSpace ℝ (Fin m)} (hkkt : P.IsKKT x lam μ) :
    P.HasStrictComplementarity x lam μ ↔ ∀ i : Fin m, -P.r x i ≠ μ i := by
  rw [P.hasStrictComplementarity_iff_lt_or_pos hkkt]
  refine forall_congr' fun i ↦ ?_
  have hr : P.r x i ≤ 0 := hkkt.2.2.1 i
  have hμ : 0 ≤ μ i := hkkt.2.2.2.1 i
  rcases mul_eq_zero.1 (hkkt.2.2.2.2 i) with hr0 | hμ0
  · rw [hr0, neg_zero]
    refine ⟨fun h ↦ ?_, fun hne ↦ Or.inr (lt_of_le_of_ne hμ hne)⟩
    rcases h with hlt | hpos
    · exact absurd hlt (lt_irrefl 0)
    · exact hpos.ne
  · rw [hμ0]
    refine ⟨fun h ↦ ?_, fun hne ↦ Or.inl (lt_of_le_of_ne hr fun h0 ↦ hne (by rw [h0, neg_zero]))⟩
    rcases h with hlt | hpos
    · linarith
    · exact absurd hpos (lt_irrefl 0)

/-- The **critical cone** `C(x, μ)` of directions `w` satisfying `∇h_i(x)ᵀ w = 0`,
`⟪a_j, w⟫ = 0` for active `j` with `μ_j > 0`, and `⟪a_j, w⟫ ≤ 0` for active `j` with `μ_j = 0`. -/
def criticalCone (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | (∀ i : Fin ℓ, ⟪∇ (P.hComp i) x, w⟫_ℝ = 0) ∧
    (∀ j ∈ P.activeSet x, 0 < μ j → ⟪P.row j, w⟫_ℝ = 0) ∧
    (∀ j ∈ P.activeSet x, μ j = 0 → ⟪P.row j, w⟫_ℝ ≤ 0)}

theorem criticalCone_def (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) :
    P.criticalCone x μ =
      {w | (∀ i : Fin ℓ, ⟪∇ (P.hComp i) x, w⟫_ℝ = 0) ∧
        (∀ j ∈ P.activeSet x, 0 < μ j → ⟪P.row j, w⟫_ℝ = 0) ∧
        (∀ j ∈ P.activeSet x, μ j = 0 → ⟪P.row j, w⟫_ℝ ≤ 0)} := rfl

@[simp, grind =] theorem mem_criticalCone_iff (P : NLProblem n ℓ m)
    {x : EuclideanSpace ℝ (Fin n)} {μ : EuclideanSpace ℝ (Fin m)}
    {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ P.criticalCone x μ ↔
      (∀ i : Fin ℓ, ⟪∇ (P.hComp i) x, w⟫_ℝ = 0) ∧
      (∀ j ∈ P.activeSet x, 0 < μ j → ⟪P.row j, w⟫_ℝ = 0) ∧
      (∀ j ∈ P.activeSet x, μ j = 0 → ⟪P.row j, w⟫_ℝ ≤ 0) := Iff.rfl

/-- **Second-Order Sufficient Optimality Condition (SOSC)** at `(x, λ, μ)`: the second Fréchet
derivative of `y ↦ P.lagrangian y lam μ` is strictly positive definite on
`P.criticalCone x μ \ {0}`. -/
def HasSOSC (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ w ∈ P.criticalCone x μ, w ≠ 0 →
    0 < fderiv ℝ (fderiv ℝ (fun y ↦ P.lagrangian y lam μ)) x w w

theorem hasSOSC_def (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    P.HasSOSC x lam μ = (∀ w ∈ P.criticalCone x μ, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (fun y ↦ P.lagrangian y lam μ)) x w w) := rfl

@[simp, grind =] theorem hasSOSC_iff (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    P.HasSOSC x lam μ ↔ ∀ w ∈ P.criticalCone x μ, w ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (fun y ↦ P.lagrangian y lam μ)) x w w := Iff.rfl

/-! ### 5. Error Estimators `E_0`, `E_1`, `E_{m,0}`, `E_{m,1}`, `E_c` and Comparison Lemma -/

/-- Domain `D_0 := {(x, λ, μ) | x ∈ Ω ∧ 0 ≤ μ}` of the error estimator `E_0`. -/
def domainD0 (P : NLProblem n ℓ m) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m)) :=
  {p | p.1 ∈ P.omega ∧ ∀ i, 0 ≤ p.2.2 i}

theorem domainD0_def (P : NLProblem n ℓ m) :
    P.domainD0 = {p | p.1 ∈ P.omega ∧ ∀ i, 0 ≤ p.2.2 i} := rfl

@[simp, grind =] theorem mem_domainD0_iff (P : NLProblem n ℓ m)
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin ℓ)}
    {μ : EuclideanSpace ℝ (Fin m)} :
    (x, lam, μ) ∈ P.domainD0 ↔ x ∈ P.omega ∧ ∀ i, 0 ≤ μ i := Iff.rfl

/-- Multiplier portion `E_{m,0}(x, λ, μ) := ‖∇_x L(x, λ, μ)‖² - ⟪μ, r(x)⟫`. -/
def errorMult0 (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖P.lagrangianGradX x lam μ‖ ^ 2 - ⟪μ, P.r x⟫_ℝ

theorem errorMult0_def (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    P.errorMult0 x lam μ = ‖P.lagrangianGradX x lam μ‖ ^ 2 - ⟪μ, P.r x⟫_ℝ := rfl

/-- Multiplier portion `E_{m,1}(x, λ, μ) := ‖∇_x L(x, λ, μ)‖² + ‖Φ(-r(x), μ)‖²`. -/
def errorMult1 (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖P.lagrangianGradX x lam μ‖ ^ 2 + ‖compMin (-P.r x) μ‖ ^ 2

theorem errorMult1_def (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    P.errorMult1 x lam μ = ‖P.lagrangianGradX x lam μ‖ ^ 2 + ‖compMin (-P.r x) μ‖ ^ 2 := rfl

/-- Constraint portion `E_c(x) := ‖h(x)‖²`. -/
def errorCon (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) : ℝ := ‖P.h x‖ ^ 2

theorem errorCon_def (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) :
    P.errorCon x = ‖P.h x‖ ^ 2 := rfl

/-- First error estimator `E_0(x, λ, μ) := √(‖∇_x L(x, λ, μ)‖² + ‖h(x)‖² - ⟪μ, r(x)⟫)`. -/
def error0 (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (‖P.lagrangianGradX x lam μ‖ ^ 2 + ‖P.h x‖ ^ 2 - ⟪μ, P.r x⟫_ℝ)

theorem error0_def (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    P.error0 x lam μ =
      Real.sqrt (‖P.lagrangianGradX x lam μ‖ ^ 2 + ‖P.h x‖ ^ 2 - ⟪μ, P.r x⟫_ℝ) := rfl

/-- Second error estimator `E_1(x, λ, μ) := √(‖∇_x L(x, λ, μ)‖² + ‖h(x)‖² + ‖Φ(-r(x), μ)‖²)`. -/
def error1 (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (‖P.lagrangianGradX x lam μ‖ ^ 2 + ‖P.h x‖ ^ 2 + ‖compMin (-P.r x) μ‖ ^ 2)

theorem error1_def (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    P.error1 x lam μ =
      Real.sqrt (‖P.lagrangianGradX x lam μ‖ ^ 2 + ‖P.h x‖ ^ 2 + ‖compMin (-P.r x) μ‖ ^ 2) := rfl

/-- On `D_0`, the inner product `⟪μ, P.r x⟫_ℝ` is nonpositive. -/
theorem inner_mu_r_nonpos_of_mem_domainD0 (P : NLProblem n ℓ m)
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin ℓ)}
    {μ : EuclideanSpace ℝ (Fin m)} (hD : (x, lam, μ) ∈ P.domainD0) : ⟪μ, P.r x⟫_ℝ ≤ 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hD.1 i) (hD.2 i)

/-- Nonnegativity of `E_{m,0}` on `D_0`. -/
theorem errorMult0_nonneg (P : NLProblem n ℓ m) {x : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin ℓ)} {μ : EuclideanSpace ℝ (Fin m)}
    (hD : (x, lam, μ) ∈ P.domainD0) : 0 ≤ P.errorMult0 x lam μ := by
  rw [errorMult0_def]
  linarith [sq_nonneg ‖P.lagrangianGradX x lam μ‖, P.inner_mu_r_nonpos_of_mem_domainD0 hD]

theorem errorMult1_nonneg (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    0 ≤ P.errorMult1 x lam μ := by rw [errorMult1_def]; positivity

theorem errorCon_nonneg (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ P.errorCon x := sq_nonneg _

theorem error0_nonneg (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    0 ≤ P.error0 x lam μ := Real.sqrt_nonneg _

theorem error1_nonneg (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    0 ≤ P.error1 x lam μ := Real.sqrt_nonneg _

/-- Decomposition `E_0(x, λ, μ)² = E_{m,0}(x, λ, μ) + E_c(x)` on `D_0`. -/
theorem error0_sq_eq (P : NLProblem n ℓ m) {x : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin ℓ)} {μ : EuclideanSpace ℝ (Fin m)}
    (hD : (x, lam, μ) ∈ P.domainD0) :
    P.error0 x lam μ ^ 2 = P.errorMult0 x lam μ + P.errorCon x := by
  rw [error0_def, errorMult0_def, errorCon_def, Real.sq_sqrt (by
    linarith [sq_nonneg ‖P.lagrangianGradX x lam μ‖, sq_nonneg ‖P.h x‖,
      P.inner_mu_r_nonpos_of_mem_domainD0 hD])]; ring

/-- Unconditional decomposition `E_1(x, λ, μ)² = E_{m,1}(x, λ, μ) + E_c(x)`. -/
theorem error1_sq_eq (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    P.error1 x lam μ ^ 2 = P.errorMult1 x lam μ + P.errorCon x := by
  rw [error1_def, errorMult1_def, errorCon_def, Real.sq_sqrt (by positivity)]; ring

/-- `E_1(x, λ, μ) = 0` iff `(x, λ, μ)` is a KKT point of `P`. -/
theorem error1_eq_zero_iff (P : NLProblem n ℓ m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    P.error1 x lam μ = 0 ↔ P.IsKKT x lam μ := by
  rw [show (P.error1 x lam μ = 0) ↔ (P.error1 x lam μ ^ 2 = 0) from
    ⟨fun h ↦ by rw [h]; ring, fun h ↦ sq_eq_zero_iff.1 h⟩,
    P.error1_sq_eq, errorMult1_def, errorCon_def, isKKT_iff]
  have hsum :
      (‖P.lagrangianGradX x lam μ‖ ^ 2 + ‖compMin (-P.r x) μ‖ ^ 2) + ‖P.h x‖ ^ 2 = 0 ↔
        P.lagrangianGradX x lam μ = 0 ∧ compMin (-P.r x) μ = 0 ∧ P.h x = 0 := by
    refine ⟨fun h ↦ ⟨norm_eq_zero.1 <| sq_eq_zero_iff.1 <| ?_,
      norm_eq_zero.1 <| sq_eq_zero_iff.1 <| ?_, norm_eq_zero.1 <| sq_eq_zero_iff.1 <| ?_⟩,
      fun ⟨h1, h2, h3⟩ ↦ by simp [h1, h2, h3]⟩ <;>
      nlinarith [sq_nonneg ‖P.lagrangianGradX x lam μ‖, sq_nonneg ‖compMin (-P.r x) μ‖,
        sq_nonneg ‖P.h x‖]
  rw [hsum, compMin_eq_zero_iff]
  simp only [PiLp.neg_apply, neg_nonneg, neg_mul, neg_eq_zero, mem_omega_iff]
  exact ⟨fun ⟨hg, hcm, hh⟩ ↦
      ⟨hg, hh, fun i ↦ (hcm i).1, fun i ↦ (hcm i).2.1, fun i ↦ (hcm i).2.2⟩,
    fun ⟨hg, hh, hω, hμ, hcs⟩ ↦ ⟨hg, fun i ↦ ⟨hω i, hμ i, hcs i⟩, hh⟩⟩

/-- On `D_0`, `E_0(x, λ, μ) = 0` iff `(x, λ, μ)` is a KKT point of `P`. -/
theorem error0_eq_zero_iff (P : NLProblem n ℓ m) {x : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin ℓ)} {μ : EuclideanSpace ℝ (Fin m)}
    (hD : (x, lam, μ) ∈ P.domainD0) :
    P.error0 x lam μ = 0 ↔ P.IsKKT x lam μ := by
  rw [show (P.error0 x lam μ = 0) ↔ (P.error0 x lam μ ^ 2 = 0) from
    ⟨fun h ↦ by rw [h]; ring, fun h ↦ sq_eq_zero_iff.1 h⟩,
    P.error0_sq_eq hD, errorMult0_def, errorCon_def, isKKT_iff]
  have hinner_np := P.inner_mu_r_nonpos_of_mem_domainD0 hD
  constructor
  · intro h
    have hg : P.lagrangianGradX x lam μ = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <| by
      nlinarith [sq_nonneg ‖P.lagrangianGradX x lam μ‖, sq_nonneg ‖P.h x‖]
    have hh : P.h x = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <| by
      nlinarith [sq_nonneg ‖P.lagrangianGradX x lam μ‖, sq_nonneg ‖P.h x‖]
    have hinner : ⟪μ, P.r x⟫_ℝ = 0 := by
      nlinarith [sq_nonneg ‖P.lagrangianGradX x lam μ‖, sq_nonneg ‖P.h x‖]
    have hcs : ∀ i : Fin m, P.r x i * μ i = 0 := by
      have hneg : ∑ i : Fin m, -(P.r x i * μ i) = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
        simp only [star_trivial, dotProduct] at hinner
        rw [Finset.sum_neg_distrib, hinner, neg_zero]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (hD.1 i) (hD.2 i))).1 hneg
      exact fun i ↦ neg_eq_zero.1 (hall i (Finset.mem_univ i))
    exact ⟨hg, hh, hD.1, hD.2, hcs⟩
  · rintro ⟨hg, hh, _, _, hcs⟩
    have hinner : ⟪μ, P.r x⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      exact Finset.sum_eq_zero fun i _ ↦ hcs i
    simp [hg, hh, hinner]

/-- **Comparison of multiplier error estimators**: on `D_0`,
`E_{m,1}(x, λ, μ) ≤ E_{m,0}(x, λ, μ)`. -/
theorem errorMult1_le_errorMult0 (P : NLProblem n ℓ m) {x : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin ℓ)} {μ : EuclideanSpace ℝ (Fin m)}
    (hD : (x, lam, μ) ∈ P.domainD0) :
    P.errorMult1 x lam μ ≤ P.errorMult0 x lam μ := by
  rw [errorMult1_def, errorMult0_def]
  have hle : ‖compMin (-P.r x) μ‖ ^ 2 ≤ ⟪-P.r x, μ⟫_ℝ :=
    norm_compMin_sq_le_inner (fun i ↦ neg_nonneg.2 (hD.1 i)) hD.2
  rw [inner_neg_left, real_inner_comm μ (P.r x)] at hle
  linarith

/-- **Comparison of full error estimators**: on `D_0`, `E_1(x, λ, μ) ≤ E_0(x, λ, μ)`. -/
theorem error1_le_error0 (P : NLProblem n ℓ m) {x : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin ℓ)} {μ : EuclideanSpace ℝ (Fin m)}
    (hD : (x, lam, μ) ∈ P.domainD0) :
    P.error1 x lam μ ≤ P.error0 x lam μ := by
  rw [← sq_le_sq₀ (P.error1_nonneg x lam μ) (P.error0_nonneg x lam μ),
    P.error1_sq_eq, P.error0_sq_eq hD]
  linarith [P.errorMult1_le_errorMult0 hD]

end NLProblem

end Papers.arxiv_2107_07479
