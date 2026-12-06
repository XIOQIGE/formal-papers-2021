module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Chen, Andrew L. Liu, "Distributed and
   Asynchronous Algorithms for N-block Convex Optimization with Coupling Constraints",
   arXiv:2103.13560 (v1), https://arxiv.org/abs/2103.13560. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13560.SynchronousPCPM

/-!
# Asynchronous N-Block Predictor-Corrector Proximal Multiplier Method

This module formalizes the linearly coupled $N$-block problem, bounded-delay asynchronous schedules,
Algorithms 2–3 (`AN-PCPM` main and worker processors), and Lemma 3.1 (strong-convexity proximal
minimization three-point inequality), in Lean with standard Lean axioms.

## Main declarations

- **Linearly coupled problem and $M = 0$ bridge**:
  - `Papers.arxiv_2103_13560.linearFeasibleSet`,
    `Papers.arxiv_2103_13560.IsLinearPrimalOptimal`,
    `Papers.arxiv_2103_13560.linearLagrangian`,
    `Papers.arxiv_2103_13560.IsLinearSaddlePoint`,
    `Papers.arxiv_2103_13560.HasLinearSlaterCQ`,
    `Papers.arxiv_2103_13560.isLinearSaddlePoint_iff_isSaddlePoint_emptyIneq`,
    `Papers.arxiv_2103_13560.exists_isLinearSaddlePoint_of_hasLinearSlaterCQ`.
- **Bounded delays and Asynchronous $N$-block PCPM (Algorithms 2–3)**:
  - `Papers.arxiv_2103_13560.HasBoundedDelay`,
    `Papers.arxiv_2103_13560.HasNonincreasingDelays`,
    `Papers.arxiv_2103_13560.HasPeriodicDelays`,
    `Papers.arxiv_2103_13560.AsyncPCPMState`,
    `Papers.arxiv_2103_13560.asyncPCPMInit`,
    `Papers.arxiv_2103_13560.asyncWorkerProxObj`,
    `Papers.arxiv_2103_13560.asyncWorkerProxStep`,
    `Papers.arxiv_2103_13560.asyncPCPMStep`,
    `Papers.arxiv_2103_13560.asyncPCPMIter`,
    `Papers.arxiv_2103_13560.asyncPCPMIter_univ_eq_pcpmIter`,
    `Papers.arxiv_2103_13560.asyncErgodicAvg`,
    `Papers.arxiv_2103_13560.linearCoupling_asyncErgodicAvg_sub_b`.
- **Strong convexity and Lemma 3.1**:
  - `Papers.arxiv_2103_13560.HasStrongConvexObjectives`,
    `Papers.arxiv_2103_13560.sigmaMin`,
    `Papers.arxiv_2103_13560.prox_min_strongConvex_three_point_le`.

## Source correspondence

- Linearly coupled problem `eq: N-LCP`: `linearFeasibleSet`, `IsLinearPrimalOptimal`,
  `linearLagrangian`, `IsLinearSaddlePoint`, `HasLinearSlaterCQ`.
- Bounded delay `def: bounded delay` and Algorithms 2–3 (`alg:AN-PCPM-M`,
  `alg:AN-PCPM-W`): `HasBoundedDelay`, `AsyncPCPMState`, `asyncPCPMInit`,
  `asyncWorkerProxStep`, `asyncPCPMStep`, `asyncPCPMIter`.
- Assumption 3.1 `assp: strong convexity` and Lemma 3.1
  `lem: Proximal Minimization Strong Convexity`: `HasStrongConvexObjectives`, `sigmaMin`,
  `prox_min_strongConvex_three_point_le`.

## Formalization Notes

- In Algorithm 2 line 10 of `arXiv:2103.13560v1` (`main.tex` line 508, unnumbered inline
  broadcast), the broadcast formula prints $\hat{\bm{\gamma}} = \bm{\lambda}^{k+1} + \rho
  \sum_{i=1}^N A_i
  \mathbf{x}_i^{k+1}$ omitting $-\mathbf{b}$, whereas Appendix B Equation (65) (`main.tex` lines
  984–986, $2\bm{\lambda}^{k+1} - \bm{\lambda}^k$) and Algorithm 2 line 5 include $-\mathbf{b}$;
  `asyncPCPMStep` uses the consistent inhomogeneous broadcast
  $\bm{\lambda}^{k+1} + \rho(\sum_{i=1}^N A_i \mathbf{x}_i^{k+1} - \mathbf{b})$.
-/

public section

open Filter Function Matrix Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2103_13560

/-! ### 1. Linearly Coupled N-Block Problem and M = 0 Bridge -/

section LinearCoupledProblem

variable {N m : ℕ} {n : Fin N → ℕ}

/-- Feasible set for the linearly coupled $N$-block optimization problem (`eq: N-LCP`,
`main.tex:438-444`). -/
@[expose, nolint defsWithUnderscore]
def linearFeasibleSet (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Set (BlockVec n) :=
  {x | (∀ i : Fin N, x i ∈ X i) ∧ linearCoupling A x = b}

theorem linearFeasibleSet_def (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    linearFeasibleSet X A b = {x | (∀ i : Fin N, x i ∈ X i) ∧ linearCoupling A x = b} := rfl

@[simp, grind =]
theorem mem_linearFeasibleSet_iff {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {x : BlockVec n} :
    x ∈ linearFeasibleSet X A b ↔ (∀ i : Fin N, x i ∈ X i) ∧ linearCoupling A x = b := .rfl

theorem linearFeasibleSet_eq_coupledFeasibleSet_emptyIneq
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    linearFeasibleSet X A b = coupledFeasibleSet X A b (emptyIneq n) := by
  ext x; simp

/-- Primal optimality for the linearly coupled $N$-block optimization problem (`eq: N-LCP`,
`main.tex:438-444`). -/
@[expose, nolint defsWithUnderscore]
def IsLinearPrimalOptimal (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xStar : BlockVec n) : Prop :=
  xStar ∈ linearFeasibleSet X A b ∧
    IsMinOn (fun x : BlockVec n ↦ ∑ i : Fin N, f i (x i)) (linearFeasibleSet X A b) xStar

theorem isLinearPrimalOptimal_def (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xStar : BlockVec n) :
    IsLinearPrimalOptimal X f A b xStar =
      (xStar ∈ linearFeasibleSet X A b ∧
        IsMinOn (fun x : BlockVec n ↦ ∑ i : Fin N, f i (x i))
          (linearFeasibleSet X A b) xStar) := rfl

@[simp, grind =]
theorem isLinearPrimalOptimal_iff {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {xStar : BlockVec n} :
    IsLinearPrimalOptimal X f A b xStar ↔
      xStar ∈ linearFeasibleSet X A b ∧
        IsMinOn (fun x : BlockVec n ↦ ∑ i : Fin N, f i (x i))
          (linearFeasibleSet X A b) xStar := .rfl

theorem isLinearPrimalOptimal_iff_isPrimalOptimal_emptyIneq
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {xStar : BlockVec n} :
    IsLinearPrimalOptimal X f A b xStar ↔ IsPrimalOptimal X f A b (emptyIneq n) xStar := by
  rw [isLinearPrimalOptimal_iff, isPrimalOptimal_iff,
    linearFeasibleSet_eq_coupledFeasibleSet_emptyIneq]

/-- Lagrangian $\mathcal{L}(\mathbf{x}, \bm{\lambda}) = \sum_{i=1}^N f_i(\mathbf{x}_i) +
\langle \bm{\lambda}, \sum_{i=1}^N A_i \mathbf{x}_i - \mathbf{b} \rangle$ of the linearly coupled
$N$-block problem (`eq: N-LCP`, `main.tex:438-444`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def linearLagrangian (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : BlockVec n) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ i : Fin N, f i (x i)) + ⟪lam, linearCoupling A x - b⟫_ℝ

theorem linearLagrangian_def (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : BlockVec n) (lam : EuclideanSpace ℝ (Fin m)) :
    linearLagrangian f A b x lam =
      (∑ i : Fin N, f i (x i)) + ⟪lam, linearCoupling A x - b⟫_ℝ := rfl

theorem linearLagrangian_eq_lagrangian_emptyIneq
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : BlockVec n) (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin 0)) :
    linearLagrangian f A b x lam = lagrangian f A b (emptyIneq n) x lam mu := by
  rw [linearLagrangian_def, lagrangian_def, Finset.univ_eq_empty (α := Fin 0),
    Finset.sum_empty, add_zero]

/-- Saddle point $(\mathbf{x}^*, \bm{\lambda}^*)$ of `linearLagrangian` on
$\prod_{i=1}^N \mathcal{X}_i \times \mathbb{R}^m$. -/
@[expose, nolint defsWithUnderscore]
def IsLinearSaddlePoint (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xStar : BlockVec n) (lamStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ i : Fin N, xStar i ∈ X i) ∧
    (∀ lam : EuclideanSpace ℝ (Fin m),
      linearLagrangian f A b xStar lam ≤ linearLagrangian f A b xStar lamStar) ∧
    (∀ x : BlockVec n, (∀ i : Fin N, x i ∈ X i) →
      linearLagrangian f A b xStar lamStar ≤ linearLagrangian f A b x lamStar)

theorem isLinearSaddlePoint_def (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (xStar : BlockVec n) (lamStar : EuclideanSpace ℝ (Fin m)) :
    IsLinearSaddlePoint X f A b xStar lamStar =
      ((∀ i : Fin N, xStar i ∈ X i) ∧
        (∀ lam : EuclideanSpace ℝ (Fin m),
          linearLagrangian f A b xStar lam ≤ linearLagrangian f A b xStar lamStar) ∧
        (∀ x : BlockVec n, (∀ i : Fin N, x i ∈ X i) →
          linearLagrangian f A b xStar lamStar ≤ linearLagrangian f A b x lamStar)) := rfl

@[simp, grind =]
theorem isLinearSaddlePoint_iff {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)} :
    IsLinearSaddlePoint X f A b xStar lamStar ↔
      (∀ i : Fin N, xStar i ∈ X i) ∧
        (∀ lam : EuclideanSpace ℝ (Fin m),
          linearLagrangian f A b xStar lam ≤ linearLagrangian f A b xStar lamStar) ∧
        (∀ x : BlockVec n, (∀ i : Fin N, x i ∈ X i) →
          linearLagrangian f A b xStar lamStar ≤ linearLagrangian f A b x lamStar) := .rfl

/-- Equivalence between `IsLinearSaddlePoint` and the $M = 0$ (`emptyIneq`) specialization of
`IsSaddlePoint`. -/
theorem isLinearSaddlePoint_iff_isSaddlePoint_emptyIneq
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)} (muStar : EuclideanSpace ℝ (Fin 0)) :
    IsLinearSaddlePoint X f A b xStar lamStar ↔
      IsSaddlePoint X f A b (emptyIneq n) xStar lamStar muStar := by
  constructor
  · intro hs
    refine ⟨hs.1, fun j ↦ Fin.elim0 j, fun lam mu _ ↦ ?_, fun x hx ↦ ?_⟩
    · simpa only [← linearLagrangian_eq_lagrangian_emptyIneq] using hs.2.1 lam
    · simpa only [← linearLagrangian_eq_lagrangian_emptyIneq] using hs.2.2 x hx
  · intro hs
    refine ⟨hs.1, fun lam ↦ ?_, fun x hx ↦ ?_⟩
    · simpa only [linearLagrangian_eq_lagrangian_emptyIneq (mu := muStar)] using
        hs.2.2.1 lam muStar hs.2.1
    · simpa only [linearLagrangian_eq_lagrangian_emptyIneq (mu := muStar)] using hs.2.2.2 x hx

theorem IsLinearSaddlePoint.linearCoupling_eq
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hs : IsLinearSaddlePoint X f A b xStar lamStar) :
    linearCoupling A xStar = b :=
  ((isLinearSaddlePoint_iff_isSaddlePoint_emptyIneq (0 : EuclideanSpace ℝ (Fin 0))).mp
    hs).linearCoupling_eq

theorem IsLinearSaddlePoint.isLinearPrimalOptimal
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hs : IsLinearSaddlePoint X f A b xStar lamStar) :
    IsLinearPrimalOptimal X f A b xStar :=
  isLinearPrimalOptimal_iff_isPrimalOptimal_emptyIneq.mpr
    (((isLinearSaddlePoint_iff_isSaddlePoint_emptyIneq (0 : EuclideanSpace ℝ (Fin 0))).mp
      hs).isPrimalOptimal)

theorem IsLinearSaddlePoint.obj_add_inner_ge
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)}
    (hs : IsLinearSaddlePoint X f A b xStar lamStar) {x : BlockVec n}
    (hx : ∀ i : Fin N, x i ∈ X i) :
    (∑ i : Fin N, f i (xStar i)) ≤
      (∑ i : Fin N, f i (x i)) + ⟪lamStar, linearCoupling A x - b⟫_ℝ := by
  have hmin := hs.2.2 x hx
  dsimp only [linearLagrangian] at hmin
  rw [hs.linearCoupling_eq, sub_self, inner_zero_right, add_zero] at hmin
  exact hmin

/-- Slater's relative-interior constraint qualification for the linearly coupled $N$-block
problem. -/
@[expose, nolint defsWithUnderscore]
def HasLinearSlaterCQ (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ xBar : BlockVec n, (∀ i : Fin N, xBar i ∈ intrinsicInterior ℝ (X i)) ∧ linearCoupling A xBar = b

theorem hasLinearSlaterCQ_def (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    HasLinearSlaterCQ X A b =
      (∃ xBar : BlockVec n,
        (∀ i : Fin N, xBar i ∈ intrinsicInterior ℝ (X i)) ∧ linearCoupling A xBar = b) := rfl

@[simp, grind =]
theorem hasLinearSlaterCQ_iff {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)} :
    HasLinearSlaterCQ X A b ↔
      ∃ xBar : BlockVec n,
        (∀ i : Fin N, xBar i ∈ intrinsicInterior ℝ (X i)) ∧ linearCoupling A xBar = b := .rfl

theorem hasLinearSlaterCQ_iff_hasSlaterCQ_emptyIneq
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)} :
    HasLinearSlaterCQ X A b ↔ HasSlaterCQ X A b (emptyIneq n) := by
  rw [hasLinearSlaterCQ_iff, hasSlaterCQ_iff]
  simp

/-- Strong duality under `HasLinearSlaterCQ`: every primal optimal solution of the convex linearly
coupled $N$-block problem admits a saddle-point multiplier $\bm{\lambda}^* \in \mathbb{R}^m$. -/
theorem exists_isLinearSaddlePoint_of_hasLinearSlaterCQ
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {xStar : BlockVec n}
    (hX_conv : ∀ i : Fin N, Convex ℝ (X i))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i))
    (hslater : HasLinearSlaterCQ X A b) (hopt : IsLinearPrimalOptimal X f A b xStar) :
    ∃ lamStar : EuclideanSpace ℝ (Fin m), IsLinearSaddlePoint X f A b xStar lamStar := by
  obtain ⟨lamStar, muStar, hs⟩ := exists_isSaddlePoint_of_hasSlaterCQ_of_isPrimalOptimal
    hX_conv hf_conv (fun j ↦ Fin.elim0 j)
    (hasLinearSlaterCQ_iff_hasSlaterCQ_emptyIneq.mp hslater)
    (isLinearPrimalOptimal_iff_isPrimalOptimal_emptyIneq.mp hopt)
  exact ⟨lamStar, (isLinearSaddlePoint_iff_isSaddlePoint_emptyIneq muStar).mpr hs⟩

end LinearCoupledProblem

/-! ### 2. Bounded Delays and Asynchronous N-Block PCPM (Algorithms 2–3) -/

section AsynchronousAlgorithm

variable {N m : ℕ} {n : Fin N → ℕ}

/-- Bounded delay schedule (Definition 3.1, `def: bounded delay`, `main.tex:469-471`):
with delay bound $\tau \ge 1$, every worker $i$ arrives at least once in
$\{j \mid j \le k \land k < j + \tau\}$ for every iteration $k \ge 0$. -/
@[expose, nolint defsWithUnderscore]
def HasBoundedDelay (τ : ℕ) (active : ℕ → Finset (Fin N)) : Prop :=
  1 ≤ τ ∧ ∀ (k : ℕ) (i : Fin N), ∃ j : ℕ, j ≤ k ∧ k < j + τ ∧ i ∈ active j

theorem hasBoundedDelay_def (τ : ℕ) (active : ℕ → Finset (Fin N)) :
    HasBoundedDelay τ active =
      (1 ≤ τ ∧ ∀ (k : ℕ) (i : Fin N), ∃ j : ℕ, j ≤ k ∧ k < j + τ ∧ i ∈ active j) := rfl

@[simp, grind =]
theorem hasBoundedDelay_iff {τ : ℕ} {active : ℕ → Finset (Fin N)} :
    HasBoundedDelay τ active ↔
      1 ≤ τ ∧ ∀ (k : ℕ) (i : Fin N), ∃ j : ℕ, j ≤ k ∧ k < j + τ ∧ i ∈ active j := .rfl

theorem mem_active_zero_of_hasBoundedDelay {τ : ℕ} {active : ℕ → Finset (Fin N)}
    (hbd : HasBoundedDelay τ active) (i : Fin N) : i ∈ active 0 := by
  obtain ⟨j, hj0, _, hij⟩ := hbd.2 0 i
  obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj0
  exact hij

theorem hasBoundedDelay_one_iff {active : ℕ → Finset (Fin N)} :
    HasBoundedDelay 1 active ↔ ∀ k : ℕ, active k = Finset.univ := by
  constructor
  · intro hbd k
    ext i
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨j, hjk, hkj, hij⟩ := hbd.2 k i
    have hjeq : j = k := by omega
    rwa [← hjeq]
  · intro huniv
    exact ⟨le_rfl, fun k i ↦ ⟨k, le_rfl, Nat.lt_succ_self k, by simp [huniv k]⟩⟩

/-- Bounded delay schedule with non-increasing inter-arrival intervals: `HasBoundedDelay τ active`
together with non-increasing gaps between consecutive arrivals of each worker $i$. -/
@[expose, nolint defsWithUnderscore]
def HasNonincreasingDelays (τ : ℕ) (active : ℕ → Finset (Fin N)) : Prop :=
  HasBoundedDelay τ active ∧
    ∀ (i : Fin N) (k₁ k₂ k₃ : ℕ), k₁ < k₂ → k₂ ≤ k₃ → i ∈ active k₁ → i ∈ active k₂ →
      (∀ j, k₁ < j → j < k₂ → i ∉ active j) →
      (∀ j, k₂ < j → j ≤ k₃ → i ∉ active j) →
      k₃ + 1 - k₂ ≤ k₂ - k₁

theorem hasNonincreasingDelays_def (τ : ℕ) (active : ℕ → Finset (Fin N)) :
    HasNonincreasingDelays τ active =
      (HasBoundedDelay τ active ∧
        ∀ (i : Fin N) (k₁ k₂ k₃ : ℕ), k₁ < k₂ → k₂ ≤ k₃ → i ∈ active k₁ → i ∈ active k₂ →
          (∀ j, k₁ < j → j < k₂ → i ∉ active j) →
          (∀ j, k₂ < j → j ≤ k₃ → i ∉ active j) →
          k₃ + 1 - k₂ ≤ k₂ - k₁) := rfl

@[simp, grind =]
theorem hasNonincreasingDelays_iff {τ : ℕ} {active : ℕ → Finset (Fin N)} :
    HasNonincreasingDelays τ active ↔
      HasBoundedDelay τ active ∧
        ∀ (i : Fin N) (k₁ k₂ k₃ : ℕ), k₁ < k₂ → k₂ ≤ k₃ → i ∈ active k₁ → i ∈ active k₂ →
          (∀ j, k₁ < j → j < k₂ → i ∉ active j) →
          (∀ j, k₂ < j → j ≤ k₃ → i ∉ active j) →
          k₃ + 1 - k₂ ≤ k₂ - k₁ := .rfl

/-- Per-worker periodic arrival schedule where worker $i$ arrives exactly when $p_i \mid k$ with
$1 \le p_i \le \tau$. -/
@[expose, nolint defsWithUnderscore]
def HasPeriodicDelays (τ : ℕ) (p : Fin N → ℕ) (active : ℕ → Finset (Fin N)) : Prop :=
  1 ≤ τ ∧ (∀ i : Fin N, 1 ≤ p i ∧ p i ≤ τ) ∧ ∀ (k : ℕ) (i : Fin N), i ∈ active k ↔ p i ∣ k

theorem hasPeriodicDelays_univ (N : ℕ) :
    HasPeriodicDelays 1 (fun _ : Fin N ↦ 1) (fun _ ↦ Finset.univ) :=
  ⟨le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ _ ↦ by simp⟩

theorem hasBoundedDelay_of_hasPeriodicDelays {τ : ℕ} {p : Fin N → ℕ}
    {active : ℕ → Finset (Fin N)} (hp : HasPeriodicDelays τ p active) :
    HasBoundedDelay τ active := by
  refine ⟨hp.1, fun k i ↦ ?_⟩
  have hpi := (hp.2.1 i).1
  have hpiτ := (hp.2.1 i).2
  let j := (k / p i) * p i
  refine ⟨j, Nat.div_mul_le_self k (p i), ?_, (hp.2.2 j i).mpr ⟨k / p i, by dsimp [j]; ring⟩⟩
  have hlt := Nat.lt_div_mul_add (a := k) hpi
  change k < j + τ
  omega

theorem hasNonincreasingDelays_of_hasPeriodicDelays {τ : ℕ} {p : Fin N → ℕ}
    {active : ℕ → Finset (Fin N)} (hp : HasPeriodicDelays τ p active) :
    HasNonincreasingDelays τ active := by
  refine ⟨hasBoundedDelay_of_hasPeriodicDelays hp,
    fun i k₁ k₂ k₃ hk₁₂ hk₂₃ hik₁ hik₂ hgap₁ hgap₂ ↦ ?_⟩
  have hpi_pos : 0 < p i := (hp.2.1 i).1
  obtain ⟨r₁, hr₁⟩ := (hp.2.2 k₁ i).mp hik₁
  obtain ⟨r₂, hr₂⟩ := (hp.2.2 k₂ i).mp hik₂
  have hr₁₂ : r₁ < r₂ := by nlinarith
  have hk₁_add : k₁ + p i = p i * (r₁ + 1) := by rw [hr₁]; ring
  have hk₂_add : k₂ + p i = p i * (r₂ + 1) := by rw [hr₂]; ring
  have hk₂_ge : k₁ + p i ≤ k₂ := by
    have : p i * (r₁ + 1) ≤ p i * r₂ := Nat.mul_le_mul_left (p i) hr₁₂
    omega
  have hk₂_eq : k₂ = k₁ + p i := by
    by_contra hne
    have hgt : k₁ + p i < k₂ := lt_of_le_of_ne hk₂_ge (Ne.symm hne)
    exact hgap₁ (k₁ + p i) (by omega) hgt ((hp.2.2 (k₁ + p i) i).mpr ⟨r₁ + 1, hk₁_add⟩)
  have hk₃_lt : k₃ < k₂ + p i := by
    by_contra hge; push Not at hge
    exact hgap₂ (k₂ + p i) (by omega) hge ((hp.2.2 (k₂ + p i) i).mpr ⟨r₂ + 1, hk₂_add⟩)
  omega

/-- Iterate state of asynchronous $N$-block PCPM (Algorithm 2, `alg:AN-PCPM-M`,
`main.tex:473-513`), storing the master primal-dual pair together with each worker's local proximal
center and most recently received predictor multiplier. -/
structure AsyncPCPMState (N m : ℕ) (n : Fin N → ℕ) where
  /-- Current master primal iterate $\mathbf{x}^k$. -/
  x : BlockVec n
  /-- Current master dual iterate $\bm{\lambda}^k$. -/
  lam : EuclideanSpace ℝ (Fin m)
  /-- Each worker $i$'s local proximal center $\hat{\mathbf{x}}_i$. -/
  xHat : BlockVec n
  /-- Last broadcast predictor $\hat{\bm{\gamma}}_i$ received by worker $i$. -/
  gamHat : Fin N → EuclideanSpace ℝ (Fin m)

attribute [nolint defsWithUnderscore] AsyncPCPMState.x AsyncPCPMState.lam
  AsyncPCPMState.xHat AsyncPCPMState.gamHat

@[ext]
theorem AsyncPCPMState.ext {s₁ s₂ : AsyncPCPMState N m n}
    (hx : s₁.x = s₂.x) (hlam : s₁.lam = s₂.lam) (hxHat : s₁.xHat = s₂.xHat)
    (hgamHat : s₁.gamHat = s₂.gamHat) : s₁ = s₂ := by
  cases s₁; cases s₂; congr

/-- Initial state of asynchronous $N$-block PCPM (Algorithm 2, `alg:AN-PCPM-M`,
`main.tex:477-484`) from $(\mathbf{x}^0, \bm{\lambda}^0)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def asyncPCPMInit (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) (x₀ : BlockVec n)
    (lam₀ : EuclideanSpace ℝ (Fin m)) : AsyncPCPMState N m n where
  x := x₀
  lam := lam₀
  xHat := x₀
  gamHat := fun _ ↦ lam₀ + ρ • (linearCoupling A x₀ - b)

theorem asyncPCPMInit_def (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) (x₀ : BlockVec n)
    (lam₀ : EuclideanSpace ℝ (Fin m)) :
    asyncPCPMInit A b ρ x₀ lam₀ =
      { x := x₀
        lam := lam₀
        xHat := x₀
        gamHat := fun _ ↦ lam₀ + ρ • (linearCoupling A x₀ - b) } := rfl

@[simp]
theorem asyncPCPMInit_x (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) (x₀ : BlockVec n)
    (lam₀ : EuclideanSpace ℝ (Fin m)) : (asyncPCPMInit A b ρ x₀ lam₀).x = x₀ := rfl

@[simp]
theorem asyncPCPMInit_lam (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) (x₀ : BlockVec n)
    (lam₀ : EuclideanSpace ℝ (Fin m)) : (asyncPCPMInit A b ρ x₀ lam₀).lam = lam₀ := rfl

@[simp]
theorem asyncPCPMInit_xHat (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) (x₀ : BlockVec n)
    (lam₀ : EuclideanSpace ℝ (Fin m)) : (asyncPCPMInit A b ρ x₀ lam₀).xHat = x₀ := rfl

@[simp]
theorem asyncPCPMInit_gamHat (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) (x₀ : BlockVec n)
    (lam₀ : EuclideanSpace ℝ (Fin m)) (i : Fin N) :
    (asyncPCPMInit A b ρ x₀ lam₀).gamHat i = lam₀ + ρ • (linearCoupling A x₀ - b) := rfl

/-- Worker $i$'s local proximal objective in asynchronous $N$-block PCPM
(Algorithm 3, `alg:AN-PCPM-W`, `main.tex:515-530`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def asyncWorkerProxObj (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (ρ : ℝ)
    (gamHat_i : EuclideanSpace ℝ (Fin m)) (i : Fin N) (xHat_i : EuclideanSpace ℝ (Fin (n i)))
    (z : EuclideanSpace ℝ (Fin (n i))) : ℝ :=
  f i z + ⟪gamHat_i, toEuclideanCLM (A i) z⟫_ℝ + (1 / (2 * ρ)) * ‖z - xHat_i‖ ^ 2

theorem asyncWorkerProxObj_def (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (ρ : ℝ)
    (gamHat_i : EuclideanSpace ℝ (Fin m)) (i : Fin N) (xHat_i : EuclideanSpace ℝ (Fin (n i)))
    (z : EuclideanSpace ℝ (Fin (n i))) :
    asyncWorkerProxObj f A ρ gamHat_i i xHat_i z =
      f i z + ⟪gamHat_i, toEuclideanCLM (A i) z⟫_ℝ + (1 / (2 * ρ)) * ‖z - xHat_i‖ ^ 2 := rfl

theorem asyncWorkerProxObj_eq_pcpmPrimalBlockObj
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (ρ : ℝ)
    (gamHat : EuclideanSpace ℝ (Fin m)) (nu : EuclideanSpace ℝ (Fin 0))
    (xHat : BlockVec n) (i : Fin N) (z : EuclideanSpace ℝ (Fin (n i))) :
    asyncWorkerProxObj f A ρ gamHat i (xHat i) z =
      pcpmPrimalBlockObj f A (emptyIneq n) ρ gamHat nu xHat i z := by
  rw [asyncWorkerProxObj_def, pcpmPrimalBlockObj_def, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero]

theorem existsUnique_isMinOn_asyncWorkerProxObj
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) {ρ : ℝ}
    (gamHat_i : EuclideanSpace ℝ (Fin m)) (i : Fin N) (xHat_i : EuclideanSpace ℝ (Fin (n i)))
    (hXi_ne : (X i).Nonempty) (hXi_closed : IsClosed (X i))
    (hfi_conv : ConvexOn ℝ (X i) (f i)) (hfi_cont : ContinuousOn (f i) (X i)) (hρ : 0 < ρ) :
    ∃! zHat : EuclideanSpace ℝ (Fin (n i)),
      zHat ∈ X i ∧ IsMinOn (asyncWorkerProxObj f A ρ gamHat_i i xHat_i) (X i) zHat := by
  have hconv : ConvexOn ℝ (X i) (fun z ↦ f i z + ⟪gamHat_i, toEuclideanCLM (A i) z⟫_ℝ) :=
    hfi_conv.add ⟨hfi_conv.1, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [map_add, map_smul, inner_add_right, real_inner_smul_right, smul_eq_mul]
      exact le_rfl⟩
  have hcont : ContinuousOn (fun z ↦ f i z + ⟪gamHat_i, toEuclideanCLM (A i) z⟫_ℝ) (X i) :=
    hfi_cont.add (Continuous.continuousOn (by fun_prop))
  exact existsUnique_isMinOn_prox hXi_ne hXi_closed hconv hcont hρ xHat_i

/-- Worker $i$'s local proximal minimization step on $\mathcal{X}_i$
(Algorithm 3, `alg:AN-PCPM-W`, `main.tex:515-530`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def asyncWorkerProxStep
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (ρ : ℝ)
    (gamHat_i : EuclideanSpace ℝ (Fin m)) (i : Fin N) (xHat_i : EuclideanSpace ℝ (Fin (n i))) :
    EuclideanSpace ℝ (Fin (n i)) := by
  classical
  exact if h : ∃ z ∈ X i, IsMinOn (asyncWorkerProxObj f A ρ gamHat_i i xHat_i) (X i) z
    then h.choose else xHat_i

theorem asyncWorkerProxStep_mem_and_isMinOn
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) {ρ : ℝ}
    (gamHat_i : EuclideanSpace ℝ (Fin m)) (i : Fin N) (xHat_i : EuclideanSpace ℝ (Fin (n i)))
    (hXi_ne : (X i).Nonempty) (hXi_closed : IsClosed (X i))
    (hfi_conv : ConvexOn ℝ (X i) (f i)) (hfi_cont : ContinuousOn (f i) (X i)) (hρ : 0 < ρ) :
    asyncWorkerProxStep X f A ρ gamHat_i i xHat_i ∈ X i ∧
      IsMinOn (asyncWorkerProxObj f A ρ gamHat_i i xHat_i) (X i)
        (asyncWorkerProxStep X f A ρ gamHat_i i xHat_i) := by
  classical
  obtain ⟨zHat, hzHat, _⟩ := existsUnique_isMinOn_asyncWorkerProxObj A gamHat_i i xHat_i
    hXi_ne hXi_closed hfi_conv hfi_cont hρ
  have hex : ∃ z ∈ X i, IsMinOn (asyncWorkerProxObj f A ρ gamHat_i i xHat_i) (X i) z :=
    ⟨zHat, hzHat.1, hzHat.2⟩
  dsimp only [asyncWorkerProxStep]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact ⟨hex.choose_spec.1, hex.choose_spec.2⟩

theorem asyncWorkerProxStep_eq_of_isMinOn
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) {ρ : ℝ}
    (gamHat_i : EuclideanSpace ℝ (Fin m)) (i : Fin N) (xHat_i : EuclideanSpace ℝ (Fin (n i)))
    (hXi_ne : (X i).Nonempty) (hXi_closed : IsClosed (X i))
    (hfi_conv : ConvexOn ℝ (X i) (f i)) (hfi_cont : ContinuousOn (f i) (X i)) (hρ : 0 < ρ)
    {zHat : EuclideanSpace ℝ (Fin (n i))} (hzHat_mem : zHat ∈ X i)
    (hzHat_min : IsMinOn (asyncWorkerProxObj f A ρ gamHat_i i xHat_i) (X i) zHat) :
    asyncWorkerProxStep X f A ρ gamHat_i i xHat_i = zHat := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_asyncWorkerProxObj A gamHat_i i xHat_i
    hXi_ne hXi_closed hfi_conv hfi_cont hρ
  have hstep := asyncWorkerProxStep_mem_and_isMinOn A gamHat_i i xHat_i
    hXi_ne hXi_closed hfi_conv hfi_cont hρ
  exact (huniq _ hstep).trans (huniq zHat ⟨hzHat_mem, hzHat_min⟩).symm

/-- One iteration of asynchronous $N$-block PCPM (Algorithm 2, `alg:AN-PCPM-M`,
`main.tex:473-513`) for active worker set `active_k`, using the inhomogeneous predictor broadcast
$\bm{\lambda}^{k+1} + \rho(\sum_{i=1}^N A_i \mathbf{x}_i^{k+1} - \mathbf{b}) =
2\bm{\lambda}^{k+1} - \bm{\lambda}^k$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def asyncPCPMStep
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (active_k : Finset (Fin N)) (s : AsyncPCPMState N m n) : AsyncPCPMState N m n :=
  let xNext : BlockVec n := fun i ↦
    if i ∈ active_k then asyncWorkerProxStep X f A ρ (s.gamHat i) i (s.xHat i) else s.x i
  let lamNext : EuclideanSpace ℝ (Fin m) := s.lam + ρ • (linearCoupling A xNext - b)
  let gamBroadcast : EuclideanSpace ℝ (Fin m) := lamNext + ρ • (linearCoupling A xNext - b)
  { x := xNext
    lam := lamNext
    xHat := fun i ↦ if i ∈ active_k then xNext i else s.xHat i
    gamHat := fun i ↦ if i ∈ active_k then gamBroadcast else s.gamHat i }

theorem asyncPCPMStep_def
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (active_k : Finset (Fin N)) (s : AsyncPCPMState N m n) :
    asyncPCPMStep X f A b ρ active_k s =
      let xNext : BlockVec n := fun i ↦
        if i ∈ active_k then asyncWorkerProxStep X f A ρ (s.gamHat i) i (s.xHat i) else s.x i
      let lamNext : EuclideanSpace ℝ (Fin m) := s.lam + ρ • (linearCoupling A xNext - b)
      let gamBroadcast : EuclideanSpace ℝ (Fin m) := lamNext + ρ • (linearCoupling A xNext - b)
      { x := xNext
        lam := lamNext
        xHat := fun i ↦ if i ∈ active_k then xNext i else s.xHat i
        gamHat := fun i ↦ if i ∈ active_k then gamBroadcast else s.gamHat i } := rfl

@[simp]
theorem asyncPCPMStep_x
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (active_k : Finset (Fin N)) (s : AsyncPCPMState N m n) (i : Fin N) :
    (asyncPCPMStep X f A b ρ active_k s).x i =
      if i ∈ active_k then asyncWorkerProxStep X f A ρ (s.gamHat i) i (s.xHat i) else s.x i :=
  rfl

@[simp]
theorem asyncPCPMStep_lam
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (active_k : Finset (Fin N)) (s : AsyncPCPMState N m n) :
    (asyncPCPMStep X f A b ρ active_k s).lam =
      s.lam + ρ • (linearCoupling A (asyncPCPMStep X f A b ρ active_k s).x - b) := rfl

@[simp]
theorem asyncPCPMStep_xHat
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (active_k : Finset (Fin N)) (s : AsyncPCPMState N m n) (i : Fin N) :
    (asyncPCPMStep X f A b ρ active_k s).xHat i =
      if i ∈ active_k then (asyncPCPMStep X f A b ρ active_k s).x i else s.xHat i := rfl

@[simp]
theorem asyncPCPMStep_gamHat
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (active_k : Finset (Fin N)) (s : AsyncPCPMState N m n) (i : Fin N) :
    (asyncPCPMStep X f A b ρ active_k s).gamHat i =
      if i ∈ active_k then
        (asyncPCPMStep X f A b ρ active_k s).lam +
          ρ • (linearCoupling A (asyncPCPMStep X f A b ρ active_k s).x - b)
      else s.gamHat i := rfl

theorem asyncPCPMStep_gamBroadcast_eq (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (active_k : Finset (Fin N)) (s : AsyncPCPMState N m n) :
    let sNext := asyncPCPMStep X f A b ρ active_k s
    sNext.lam + ρ • (linearCoupling A sNext.x - b) = 2 • sNext.lam - s.lam := by
  dsimp only [asyncPCPMStep]
  rw [two_smul]
  abel

/-- Trajectory $\{s^k\}_{k \ge 0}$ generated by asynchronous $N$-block PCPM (Algorithm 2,
`alg:AN-PCPM-M`, `main.tex:473-513`) along arrival schedule `active`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def asyncPCPMIter
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (active : ℕ → Finset (Fin N)) (s₀ : AsyncPCPMState N m n) :
    ℕ → AsyncPCPMState N m n
  | 0 => s₀
  | k + 1 => asyncPCPMStep X f A b ρ (active k) (asyncPCPMIter X f A b ρ active s₀ k)

@[simp, grind =]
theorem asyncPCPMIter_zero
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (active : ℕ → Finset (Fin N)) (s₀ : AsyncPCPMState N m n) :
    asyncPCPMIter X f A b ρ active s₀ 0 = s₀ := rfl

@[simp, grind =]
theorem asyncPCPMIter_succ
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (active : ℕ → Finset (Fin N)) (s₀ : AsyncPCPMState N m n) (k : ℕ) :
    asyncPCPMIter X f A b ρ active s₀ (k + 1) =
      asyncPCPMStep X f A b ρ (active k) (asyncPCPMIter X f A b ρ active s₀ k) := rfl

/-- Exact equivalence between full-participation `asyncPCPMIter` (`active = fun _ ↦ Finset.univ`)
and synchronous `pcpmIter` with $M = 0$. -/
theorem asyncPCPMIter_univ_eq_pcpmIter
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {ρ : ℝ} (hρ : 0 < ρ) (x₀ : BlockVec n) (lam₀ : EuclideanSpace ℝ (Fin m))
    (mu₀ : EuclideanSpace ℝ (Fin 0))
    (hX_ne : ∀ i : Fin N, (X i).Nonempty) (hX_closed : ∀ i : Fin N, IsClosed (X i))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i))
    (hf_cont : ∀ i : Fin N, ContinuousOn (f i) (X i)) :
    ∀ k : ℕ,
      let sa := asyncPCPMIter X f A b ρ (fun _ ↦ Finset.univ) (asyncPCPMInit A b ρ x₀ lam₀) k
      let sp := pcpmIter X f A b (emptyIneq n) ρ { x := x₀, lam := lam₀, mu := mu₀ } k
      sa.x = sp.x ∧ sa.lam = sp.lam ∧ sa.xHat = sp.x ∧
        sa.gamHat = fun _ ↦ pcpmPredictorGam A b ρ sp.x sp.lam := by
  intro k
  induction k with
  | zero =>
    rw [asyncPCPMIter_zero, pcpmIter_zero]
    refine ⟨rfl, rfl, rfl, funext fun _ ↦ ?_⟩
    rw [asyncPCPMInit_gamHat, pcpmPredictorGam_def]
  | succ k ih =>
    rcases ih with ⟨hx, hlam, hxHat, hgamHat⟩
    set sa := asyncPCPMIter X f A b ρ (fun _ ↦ Finset.univ) (asyncPCPMInit A b ρ x₀ lam₀) k
    set sp := pcpmIter X f A b (emptyIneq n) ρ { x := x₀, lam := lam₀, mu := mu₀ } k
    have hx_next : (asyncPCPMStep X f A b ρ Finset.univ sa).x =
        (pcpmStep X f A b (emptyIneq n) ρ sp).x := by
      ext i
      have hmin_p := pcpmPrimalStep_mem_and_isMinOn (X := X) (f := f) A
        (g := emptyIneq n) (pcpmPredictorGam A b ρ sp.x sp.lam)
        (nu := pcpmPredictorNu (emptyIneq n) ρ sp.x sp.mu)
        sp.x hX_ne hX_closed hf_conv hf_cont (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)
        (pcpmPredictorNu_mem_nonnegOrthant (emptyIneq n) ρ sp.x sp.mu) hρ i
      have hmin_a : IsMinOn (asyncWorkerProxObj f A ρ (sa.gamHat i) i (sa.xHat i)) (X i)
          ((pcpmStep X f A b (emptyIneq n) ρ sp).x i) := by
        intro z hz
        change asyncWorkerProxObj f A ρ (sa.gamHat i) i (sa.xHat i)
            ((pcpmStep X f A b (emptyIneq n) ρ sp).x i) ≤
          asyncWorkerProxObj f A ρ (sa.gamHat i) i (sa.xHat i) z
        rw [hgamHat, hxHat, asyncWorkerProxObj_eq_pcpmPrimalBlockObj f A ρ _
          (pcpmPredictorNu (emptyIneq n) ρ sp.x sp.mu),
          asyncWorkerProxObj_eq_pcpmPrimalBlockObj f A ρ _
          (pcpmPredictorNu (emptyIneq n) ρ sp.x sp.mu)]
        exact hmin_p.2 hz
      have hstep_a : (asyncPCPMStep X f A b ρ Finset.univ sa).x i =
          asyncWorkerProxStep X f A ρ (sa.gamHat i) i (sa.xHat i) := by
        rw [asyncPCPMStep_x, ite_eq_left (Finset.mem_univ i)]
      have heq_vec : asyncWorkerProxStep X f A ρ (sa.gamHat i) i (sa.xHat i) =
          (pcpmStep X f A b (emptyIneq n) ρ sp).x i :=
        asyncWorkerProxStep_eq_of_isMinOn A (sa.gamHat i) i (sa.xHat i)
          (hX_ne i) (hX_closed i) (hf_conv i) (hf_cont i) hρ hmin_p.1 hmin_a
      rw [hstep_a, heq_vec]
    have hlam_next : (asyncPCPMStep X f A b ρ Finset.univ sa).lam =
        (pcpmStep X f A b (emptyIneq n) ρ sp).lam := by
      change sa.lam + ρ • (linearCoupling A (asyncPCPMStep X f A b ρ Finset.univ sa).x - b) =
        sp.lam + ρ • (linearCoupling A (pcpmStep X f A b (emptyIneq n) ρ sp).x - b)
      rw [hlam, hx_next]
    refine ⟨hx_next, hlam_next, ?_, ?_⟩
    · ext i
      have hxHat_eq : (asyncPCPMIter X f A b ρ (fun _ ↦ Finset.univ)
          (asyncPCPMInit A b ρ x₀ lam₀) (k + 1)).xHat i =
          (asyncPCPMStep X f A b ρ Finset.univ sa).x i := by
        rw [asyncPCPMIter_succ, asyncPCPMStep_xHat, ite_eq_left (Finset.mem_univ i)]
      rw [hxHat_eq, hx_next]; rfl
    · ext i
      have hgam_eq : (asyncPCPMIter X f A b ρ (fun _ ↦ Finset.univ)
          (asyncPCPMInit A b ρ x₀ lam₀) (k + 1)).gamHat i =
          (asyncPCPMStep X f A b ρ Finset.univ sa).lam +
            ρ • (linearCoupling A (asyncPCPMStep X f A b ρ Finset.univ sa).x - b) := by
        rw [asyncPCPMIter_succ, asyncPCPMStep_gamHat, ite_eq_left (Finset.mem_univ i)]
      rw [hgam_eq, hlam_next, hx_next]
      rfl

/-- 1-shifted ergodic primal average $\bar{\mathbf{x}}_i^K = \frac{1}{K} \sum_{k=0}^{K-1}
\mathbf{x}_i^{k+1}$ of asynchronous $N$-block PCPM. -/
@[expose, nolint defsWithUnderscore]
noncomputable def asyncErgodicAvg
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (active : ℕ → Finset (Fin N)) (s₀ : AsyncPCPMState N m n) (K : ℕ) : BlockVec n :=
  fun i ↦ ((K : ℝ)⁻¹) • ∑ k ∈ Finset.range K, (asyncPCPMIter X f A b ρ active s₀ (k + 1)).x i

theorem asyncErgodicAvg_def
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) (active : ℕ → Finset (Fin N)) (s₀ : AsyncPCPMState N m n) (K : ℕ) :
    asyncErgodicAvg X f A b ρ active s₀ K =
      fun i ↦ ((K : ℝ)⁻¹) •
        ∑ k ∈ Finset.range K, (asyncPCPMIter X f A b ρ active s₀ (k + 1)).x i := rfl

/-- Telescoping identity expressing the scaled ergodic coupling residual
$K(\sum_{i=1}^N A_i \bar{\mathbf{x}}_i^K - \mathbf{b})$ as
$\frac{1}{\rho}(\bm{\lambda}^K - \bm{\lambda}^0)$. -/
theorem linearCoupling_asyncErgodicAvg_sub_b
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {ρ : ℝ} (hρ : ρ ≠ 0) (active : ℕ → Finset (Fin N)) (s₀ : AsyncPCPMState N m n)
    {K : ℕ} (hK : 0 < K) :
    (K : ℝ) • (linearCoupling A (asyncErgodicAvg X f A b ρ active s₀ K) - b) =
      (1 / ρ) • ((asyncPCPMIter X f A b ρ active s₀ K).lam - s₀.lam) := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsum_coup : ∑ k ∈ Finset.range K,
      (linearCoupling A (asyncPCPMIter X f A b ρ active s₀ (k + 1)).x - b) =
      (K : ℝ) • (linearCoupling A (asyncErgodicAvg X f A b ρ active s₀ K) - b) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub]
    congr 1
    · rw [linearCoupling_def, asyncErgodicAvg_def]
      simp_rw [map_smul, map_sum, ← Finset.smul_sum]
      rw [smul_smul, mul_inv_cancel₀ hK_ne, one_smul]
      rw [Finset.sum_comm]
      rfl
    · rw [Nat.cast_smul_eq_nsmul]
  have htele : ∑ k ∈ Finset.range K,
      ((asyncPCPMIter X f A b ρ active s₀ (k + 1)).lam -
        (asyncPCPMIter X f A b ρ active s₀ k).lam) =
      (asyncPCPMIter X f A b ρ active s₀ K).lam - s₀.lam := by
    rw [Finset.sum_range_sub (fun k ↦ (asyncPCPMIter X f A b ρ active s₀ k).lam) K,
      asyncPCPMIter_zero]
  have hstep : ∀ k : ℕ,
      (asyncPCPMIter X f A b ρ active s₀ (k + 1)).lam -
        (asyncPCPMIter X f A b ρ active s₀ k).lam =
      ρ • (linearCoupling A (asyncPCPMIter X f A b ρ active s₀ (k + 1)).x - b) := fun k ↦ by
    change (asyncPCPMIter X f A b ρ active s₀ k).lam +
      ρ • (linearCoupling A (asyncPCPMIter X f A b ρ active s₀ (k + 1)).x - b) -
      (asyncPCPMIter X f A b ρ active s₀ k).lam = _
    abel
  simp_rw [hstep, ← Finset.smul_sum] at htele
  rw [← hsum_coup, ← htele, smul_smul, one_div, inv_mul_cancel₀ hρ, one_smul]

end AsynchronousAlgorithm

/-! ### 3. Strong Convexity and Lemma 3.1 -/

section StrongConvexityAndLemma31

/-- Blockwise strong convexity and continuity (Assumption 3.1, `assp: strong convexity`,
`main.tex:535-537`) of each objective $f_i$ on $\mathcal{X}_i$ with modulus $\sigma_i > 0$. -/
@[expose, nolint defsWithUnderscore]
def HasStrongConvexObjectives {N : ℕ} {n : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ) (σ : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, 0 < σ i ∧ StrongConvexOn (X i) (σ i) (f i) ∧ ContinuousOn (f i) (X i)

theorem hasStrongConvexObjectives_def {N : ℕ} {n : Fin N → ℕ}
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ) (σ : Fin N → ℝ) :
    HasStrongConvexObjectives X f σ =
      (∀ i : Fin N, 0 < σ i ∧ StrongConvexOn (X i) (σ i) (f i) ∧ ContinuousOn (f i) (X i)) :=
  rfl

@[simp, grind =]
theorem hasStrongConvexObjectives_iff {N : ℕ} {n : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {σ : Fin N → ℝ} :
    HasStrongConvexObjectives X f σ ↔
      ∀ i : Fin N, 0 < σ i ∧ StrongConvexOn (X i) (σ i) (f i) ∧ ContinuousOn (f i) (X i) :=
  .rfl

/-- Minimum strong-convexity modulus $\sigma_{\min} = \min_{i=1}^N \sigma_i$ ($0$ when $N = 0$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def sigmaMin {N : ℕ} (σ : Fin N → ℝ) : ℝ := by
  classical
  exact if _ : Nonempty (Fin N) then Finset.univ.inf' Finset.univ_nonempty σ else 0

theorem sigmaMin_eq_inf' {N : ℕ} [NeZero N] (σ : Fin N → ℝ) :
    sigmaMin σ = Finset.univ.inf' Finset.univ_nonempty σ := by
  classical
  have hne : Nonempty (Fin N) := ⟨0⟩
  dsimp only [sigmaMin]
  exact dite_eq_left hne

theorem sigmaMin_le {N : ℕ} (σ : Fin N → ℝ) (i : Fin N) : sigmaMin σ ≤ σ i := by
  classical
  have hne : Nonempty (Fin N) := ⟨i⟩
  dsimp only [sigmaMin]
  rw [dite_eq_left hne]
  exact Finset.inf'_le σ (Finset.mem_univ i)

theorem le_sigmaMin {N : ℕ} [NeZero N] {σ : Fin N → ℝ} {c : ℝ} (hc : ∀ i, c ≤ σ i) :
    c ≤ sigmaMin σ := by
  rw [sigmaMin_eq_inf']
  exact Finset.le_inf' Finset.univ_nonempty σ fun i _ ↦ hc i

theorem sigmaMin_pos {N : ℕ} [NeZero N] {σ : Fin N → ℝ} (hσ : ∀ i : Fin N, 0 < σ i) :
    0 < sigmaMin σ := by
  rw [sigmaMin_eq_inf']
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hσ i

theorem sigmaMin_nonneg {N : ℕ} {σ : Fin N → ℝ} (hσ : ∀ i : Fin N, 0 ≤ σ i) : 0 ≤ sigmaMin σ := by
  classical
  by_cases hne : Nonempty (Fin N)
  · dsimp only [sigmaMin]
    rw [dite_eq_left hne]
    exact Finset.le_inf' Finset.univ_nonempty σ fun i _ ↦ hσ i
  · dsimp only [sigmaMin]
    rw [dite_eq_right hne]

private lemma strongConvexOn_min_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Set E} {Φ : E → ℝ} {m : ℝ} {zHat z : E}
    (hΦ : StrongConvexOn Z m Φ) (hzHat : zHat ∈ Z) (hmin : IsMinOn Φ Z zHat) (hz : z ∈ Z) :
    (m / 2) * ‖zHat - z‖ ^ 2 ≤ Φ z - Φ zHat := by
  by_contra hlt; push Not at hlt
  set δ : ℝ := (m / 2) * ‖zHat - z‖ ^ 2 - (Φ z - Φ zHat)
  have hδ_pos : 0 < δ := sub_pos.mpr hlt
  set C : ℝ := |m / 2| * ‖zHat - z‖ ^ 2 + 1
  have hC_pos : 0 < C := by positivity
  set t : ℝ := min (1 / 2) (δ / (2 * C))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have ht0 : 0 ≤ t := ht_pos.le
  have ht1 : 0 ≤ 1 - t := by linarith [min_le_left (1 / 2) (δ / (2 * C))]
  have hsc := hΦ.2 hzHat hz ht1 ht0 (by ring)
  simp only [smul_eq_mul] at hsc
  have hmem : (1 - t) • zHat + t • z ∈ Z := hΦ.1 hzHat hz ht1 ht0 (by ring)
  have hopt : Φ zHat ≤ Φ ((1 - t) • zHat + t • z) := hmin hmem
  have h1 : (m / 2) * (1 - t) * t * ‖zHat - z‖ ^ 2 ≤ t * (Φ z - Φ zHat) := by linarith
  have h2 : (m / 2) * (1 - t) * t * ‖zHat - z‖ ^ 2 =
      t * ((m / 2) * ‖zHat - z‖ ^ 2) - t ^ 2 * ((m / 2) * ‖zHat - z‖ ^ 2) := by ring
  have h3 : (m / 2) * ‖zHat - z‖ ^ 2 ≤ |m / 2| * ‖zHat - z‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self (m / 2)) (sq_nonneg _)
  have hbound : t * ((m / 2) * ‖zHat - z‖ ^ 2 - (Φ z - Φ zHat)) ≤
      t ^ 2 * (|m / 2| * ‖zHat - z‖ ^ 2) := by nlinarith [sq_nonneg t]
  have htδ : t * δ ≤ t ^ 2 * C := by
    have hle : t ^ 2 * (|m / 2| * ‖zHat - z‖ ^ 2) ≤ t ^ 2 * C := by
      gcongr; dsimp [C]; linarith
    dsimp [δ]; exact hbound.trans hle
  have hδ_le : δ ≤ t * C := le_of_mul_le_mul_left (by simpa [sq, mul_assoc] using htδ) ht_pos
  have htC_lt : t * C < δ := by
    calc t * C ≤ (δ / (2 * C)) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC_pos.le
      _ = δ / 2 := by field_simp [hC_pos.ne']
      _ < δ := by linarith
  linarith

/-- **Strong-convexity proximal minimization three-point inequality** (Lemma 3.1,
`lem: Proximal Minimization Strong Convexity`, `main.tex:539-544`): if $F$ is
$\sigma$-strongly convex on $\mathcal{Z}$, $\rho > 0$, and $\widehat{\mathbf{z}} \in \mathcal{Z}$
minimizes $\mathbf{z} \mapsto F(\mathbf{z}) + \frac{1}{2\rho}\lVert \mathbf{z} - \bar{\mathbf{z}}
\rVert^2$ on $\mathcal{Z}$, then for every $\mathbf{z} \in \mathcal{Z}$,
$F(\widehat{\mathbf{z}}) - F(\mathbf{z}) \le
\frac{1}{2\rho}\lVert \bar{\mathbf{z}} - \mathbf{z} \rVert^2 -
\left(\frac{\sigma}{2} + \frac{1}{2\rho}\right)\lVert \widehat{\mathbf{z}} - \mathbf{z} \rVert^2 -
\frac{1}{2\rho}\lVert \widehat{\mathbf{z}} - \bar{\mathbf{z}} \rVert^2$. -/
theorem prox_min_strongConvex_three_point_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Z : Set E} {F : E → ℝ} {σ ρ : ℝ} {zBar zHat z : E}
    (hF : StrongConvexOn Z σ F) (hρ : 0 < ρ) (hzHat : zHat ∈ Z)
    (hmin : IsMinOn (fun w ↦ F w + (1 / (2 * ρ)) * ‖w - zBar‖ ^ 2) Z zHat) (hz : z ∈ Z) :
    F zHat - F z ≤
      (1 / (2 * ρ)) * ‖zBar - z‖ ^ 2 - (σ / 2 + 1 / (2 * ρ)) * ‖zHat - z‖ ^ 2 -
        (1 / (2 * ρ)) * ‖zHat - zBar‖ ^ 2 := by
  have hprox : StrongConvexOn Z (1 / ρ) (fun w ↦ (1 / (2 * ρ)) * ‖w - zBar‖ ^ 2) := by
    have h0 : ConvexOn ℝ Z (fun _ : E ↦ (0 : ℝ)) :=
      ⟨hF.1, fun _ _ _ _ a b _ _ hab ↦ by
        simp only [smul_eq_mul, mul_zero, add_zero, le_refl]⟩
    simpa only [zero_add] using strongConvexOn_add_prox_term h0 hρ zBar
  have hsum : StrongConvexOn Z (σ + 1 / ρ)
      (fun w ↦ F w + (1 / (2 * ρ)) * ‖w - zBar‖ ^ 2) := by
    have hfun : (fun r ↦ (σ + 1 / ρ) / 2 * r ^ 2) =
        (fun r ↦ σ / 2 * r ^ 2) + (fun r ↦ 1 / ρ / 2 * r ^ 2) := by
      ext r; simp only [Pi.add_apply]; ring
    change UniformConvexOn Z (fun r ↦ (σ + 1 / ρ) / 2 * r ^ 2) _
    rw [hfun]
    exact hF.add hprox
  have hgrow := strongConvexOn_min_growth hsum hzHat hmin hz
  have hrev : ‖z - zBar‖ ^ 2 = ‖zBar - z‖ ^ 2 := by rw [norm_sub_rev]
  have hmul : (σ + 1 / ρ) / 2 * ‖zHat - z‖ ^ 2 = (σ / 2 + 1 / (2 * ρ)) * ‖zHat - z‖ ^ 2 := by
    ring
  change (σ + 1 / ρ) / 2 * ‖zHat - z‖ ^ 2 ≤
    F z + 1 / (2 * ρ) * ‖z - zBar‖ ^ 2 - (F zHat + 1 / (2 * ρ) * ‖zHat - zBar‖ ^ 2) at hgrow
  rw [hmul, hrev] at hgrow
  linarith

end StrongConvexityAndLemma31


end Papers.arxiv_2103_13560
