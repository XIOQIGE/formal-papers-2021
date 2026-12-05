module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Liwei Zhang, "Stability for
   Constrained Minimax Optimization", arXiv:2111.05680v1, https://arxiv.org/abs/2111.05680.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Core Definitions for Constrained Minimax Optimization and Lower-Level JUC

Formalizes the constrained minimax problem `(1.1)`, feasible and active sets, local minimax
points, lower-level Lagrangian, bridges `lowerProgram` /
`upperProgram` to `Optimization.NonlinearProgram`, and lower-level Jacobian uniqueness
conditions from Dai and Zhang (2021, `arXiv:2111.05680v1`).

## Main declarations

- `ConstrainedMinimax`: upper/lower objective and equality/inequality constraints (`(1.1)`),
  feasible sets, active sets, Lagrangian, and bridges `lowerProgram` / `upperProgram`.
- `IsLocalMinimax`: constrained local minimax point.
- `HasLowerKKT`, `HasLowerLICQ`, `HasLowerStrictCompl`, `lowerCriticalCone`,
  `lowerCriticalConeLiteral`, `HasLowerSSOSC`, `HasLowerJUC`: lower-level Jacobian uniqueness
  conditions.

## Source correspondence

- `main.tex` (`arXiv:2111.05680v1`): Section 1 and Section 2.

## Formalization notes

- `\label{def:Jac}` (L167, L173): `lowerCriticalCone` uses the maximization critical direction
  `0 ≤ fderiv ℝ (P.obj x) y d` (the literal inequality `≤ 0` from L173 is preserved separately
  as `lowerCriticalConeLiteral` for counterexample verification), and `HasLowerSSOSC` requires
  `d ≠ 0`.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators

namespace Papers.arxiv_2111_05680

/-! ### 1. Constrained Minimax Problem and Feasible/Active Sets -/

/-- A constrained minimax optimization problem
`\min_{x \in \Phi} \max_{y \in Y(x)} f(x, y)` with upper constraints
`H(x) = 0`, `G(x) \le 0` and lower constraints `h(x, y) = 0`, `g(x, y) \le 0`. -/
@[ext]
structure ConstrainedMinimax (X Y ιH ιG ιh ιg : Type*) where
  /-- Objective function `f(x, y)`. -/
  obj : X → Y → ℝ
  /-- Upper-level equality constraints `H_j(x) = 0`. -/
  upperEq : ιH → X → ℝ
  /-- Upper-level inequality constraints `G_i(x) \le 0`. -/
  upperIneq : ιG → X → ℝ
  /-- Lower-level equality constraints `h_j(x, y) = 0`. -/
  lowerEq : ιh → X → Y → ℝ
  /-- Lower-level inequality constraints `g_i(x, y) \le 0`. -/
  lowerIneq : ιg → X → Y → ℝ

namespace ConstrainedMinimax

section BasicSets
variable {X Y ιH ιG ιh ιg : Type*}

/-- Upper-level feasibility `x \in \Phi`: `H(x) = 0` and `G(x) \le 0`. -/
def upperFeasible (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) : Prop :=
  (∀ j, P.upperEq j x = 0) ∧ (∀ i, P.upperIneq i x ≤ 0)

/-- Definitional unfolding of `ConstrainedMinimax.upperFeasible`. -/
theorem upperFeasible_def (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) :
    P.upperFeasible x = ((∀ j, P.upperEq j x = 0) ∧ (∀ i, P.upperIneq i x ≤ 0)) := rfl

@[simp, grind =]
theorem upperFeasible_iff (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) :
    P.upperFeasible x ↔ (∀ j, P.upperEq j x = 0) ∧ (∀ i, P.upperIneq i x ≤ 0) := Iff.rfl

/-- Upper-level feasible set `\Phi`. -/
def upperSet (P : ConstrainedMinimax X Y ιH ιG ιh ιg) : Set X :=
  {x | P.upperFeasible x}

/-- Definitional unfolding of `ConstrainedMinimax.upperSet`. -/
theorem upperSet_def (P : ConstrainedMinimax X Y ιH ιG ιh ιg) :
    P.upperSet = {x | P.upperFeasible x} := rfl

@[simp, grind =]
theorem mem_upperSet_iff (P : ConstrainedMinimax X Y ιH ιG ιh ιg) {x : X} :
    x ∈ P.upperSet ↔ P.upperFeasible x := Iff.rfl

/-- Lower-level feasibility `y \in Y(x)`: `h(x, y) = 0` and `g(x, y) \le 0`. -/
def lowerFeasible (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (y : Y) : Prop :=
  (∀ j, P.lowerEq j x y = 0) ∧ (∀ i, P.lowerIneq i x y ≤ 0)

/-- Definitional unfolding of `ConstrainedMinimax.lowerFeasible`. -/
theorem lowerFeasible_def (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (y : Y) :
    P.lowerFeasible x y = ((∀ j, P.lowerEq j x y = 0) ∧ (∀ i, P.lowerIneq i x y ≤ 0)) := rfl

@[simp, grind =]
theorem lowerFeasible_iff (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (y : Y) :
    P.lowerFeasible x y ↔ (∀ j, P.lowerEq j x y = 0) ∧ (∀ i, P.lowerIneq i x y ≤ 0) := Iff.rfl

/-- Lower-level feasible set `Y(x)`. -/
def lowerSet (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) : Set Y :=
  {y | P.lowerFeasible x y}

/-- Definitional unfolding of `ConstrainedMinimax.lowerSet`. -/
theorem lowerSet_def (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) :
    P.lowerSet x = {y | P.lowerFeasible x y} := rfl

@[simp, grind =]
theorem mem_lowerSet_iff (P : ConstrainedMinimax X Y ιH ιG ιh ιg) {x : X} {y : Y} :
    y ∈ P.lowerSet x ↔ P.lowerFeasible x y := Iff.rfl

/-- Active upper-level inequality index set `I(x)`. -/
def upperActive (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) : Set ιG :=
  {i | P.upperIneq i x = 0}

/-- Definitional unfolding of `ConstrainedMinimax.upperActive`. -/
theorem upperActive_def (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) :
    P.upperActive x = {i | P.upperIneq i x = 0} := rfl

@[simp, grind =]
theorem mem_upperActive_iff (P : ConstrainedMinimax X Y ιH ιG ιh ιg) {x : X} {i : ιG} :
    i ∈ P.upperActive x ↔ P.upperIneq i x = 0 := Iff.rfl

/-- Active lower-level inequality index set `I_x(y)`. -/
def lowerActive (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (y : Y) : Set ιg :=
  {i | P.lowerIneq i x y = 0}

/-- Definitional unfolding of `ConstrainedMinimax.lowerActive`. -/
theorem lowerActive_def (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (y : Y) :
    P.lowerActive x y = {i | P.lowerIneq i x y = 0} := rfl

@[simp, grind =]
theorem mem_lowerActive_iff (P : ConstrainedMinimax X Y ιH ιG ιh ιg) {x : X} {y : Y} {i : ιg} :
    i ∈ P.lowerActive x y ↔ P.lowerIneq i x y = 0 := Iff.rfl

/-- Finite subset of active lower-level inequality indices at `(x, y)`. -/
noncomputable def lowerActiveFinset [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (y : Y) : Finset ιg := by
  classical
  exact Finset.univ.filter fun i ↦ P.lowerIneq i x y = 0

/-- Membership characterization for `ConstrainedMinimax.lowerActiveFinset`. -/
@[simp, grind =]
theorem mem_lowerActiveFinset_iff [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {x : X} {y : Y} {i : ιg} :
    i ∈ P.lowerActiveFinset x y ↔ i ∈ P.lowerActive x y := by
  classical
  simp [lowerActiveFinset]

/-- Lower-level strict complementarity `\lambda_j - g_j(x, y) > 0` for all `j`. -/
def HasLowerStrictCompl (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (y : Y) (lam : ιg → ℝ) : Prop :=
  ∀ j : ιg, 0 < lam j - P.lowerIneq j x y

/-- Definitional unfolding of `ConstrainedMinimax.HasLowerStrictCompl`. -/
theorem hasLowerStrictCompl_def (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (y : Y) (lam : ιg → ℝ) :
    P.HasLowerStrictCompl x y lam = (∀ j : ιg, 0 < lam j - P.lowerIneq j x y) := rfl

@[simp, grind =]
theorem hasLowerStrictCompl_iff (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {x : X} {y : Y} {lam : ιg → ℝ} :
    P.HasLowerStrictCompl x y lam ↔ ∀ j : ιg, 0 < lam j - P.lowerIneq j x y := Iff.rfl

end BasicSets

/-! ### 2. Local Minimax Point -/

section LocalMinimaxDef
variable {X Y ιH ιG ιh ιg : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A point `(xStar, yStar)` is a **local minimax point** of `P` if `xStar \in \Phi`,
`yStar \in Y(xStar)`, and there exist `\delta_0 > 0` and `\eta : \Re \to \Re_{\ge 0}` with
`\eta(\delta) \to 0` as `\delta \to 0^+` such that for all `\delta \in (0, \delta_0]`,
`y \in Y(xStar) \cap B_\delta(yStar)`, and `x \in \Phi \cap B_\delta(xStar)`,
`f(xStar, y) \le f(xStar, yStar) \le \sup_{z \in Y(x) \cap B_{\eta(\delta)}(yStar)} f(x, z)`. -/
def IsLocalMinimax (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (xStar : X) (yStar : Y) : Prop :=
  xStar ∈ P.upperSet ∧ yStar ∈ P.lowerSet xStar ∧
    ∃ δ₀ > (0 : ℝ), ∃ η : ℝ → ℝ,
      (∀ δ ∈ Set.Ioc 0 δ₀, 0 ≤ η δ) ∧
      Tendsto η (𝓝[>] 0) (𝓝 0) ∧
      (∀ δ ∈ Set.Ioc 0 δ₀, ∀ y ∈ P.lowerSet xStar ∩ Metric.closedBall yStar δ,
        P.obj xStar y ≤ P.obj xStar yStar) ∧
      (∀ δ ∈ Set.Ioc 0 δ₀, ∀ x ∈ P.upperSet ∩ Metric.closedBall xStar δ,
        ∃ z ∈ P.lowerSet x ∩ Metric.closedBall yStar (η δ), P.obj xStar yStar ≤ P.obj x z)

/-- Definitional unfolding of `ConstrainedMinimax.IsLocalMinimax`. -/
theorem isLocalMinimax_def (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (xStar : X) (yStar : Y) :
    P.IsLocalMinimax xStar yStar =
      (xStar ∈ P.upperSet ∧ yStar ∈ P.lowerSet xStar ∧
        ∃ δ₀ > (0 : ℝ), ∃ η : ℝ → ℝ,
          (∀ δ ∈ Set.Ioc 0 δ₀, 0 ≤ η δ) ∧
          Tendsto η (𝓝[>] 0) (𝓝 0) ∧
          (∀ δ ∈ Set.Ioc 0 δ₀, ∀ y ∈ P.lowerSet xStar ∩ Metric.closedBall yStar δ,
            P.obj xStar y ≤ P.obj xStar yStar) ∧
          (∀ δ ∈ Set.Ioc 0 δ₀, ∀ x ∈ P.upperSet ∩ Metric.closedBall xStar δ,
            ∃ z ∈ P.lowerSet x ∩ Metric.closedBall yStar (η δ),
              P.obj xStar yStar ≤ P.obj x z)) := rfl

@[simp, grind =]
theorem isLocalMinimax_iff (P : ConstrainedMinimax X Y ιH ιG ιh ιg) {xStar : X} {yStar : Y} :
    P.IsLocalMinimax xStar yStar ↔
      xStar ∈ P.upperSet ∧ yStar ∈ P.lowerSet xStar ∧
        ∃ δ₀ > (0 : ℝ), ∃ η : ℝ → ℝ,
          (∀ δ ∈ Set.Ioc 0 δ₀, 0 ≤ η δ) ∧
          Tendsto η (𝓝[>] 0) (𝓝 0) ∧
          (∀ δ ∈ Set.Ioc 0 δ₀, ∀ y ∈ P.lowerSet xStar ∩ Metric.closedBall yStar δ,
            P.obj xStar y ≤ P.obj xStar yStar) ∧
          (∀ δ ∈ Set.Ioc 0 δ₀, ∀ x ∈ P.upperSet ∩ Metric.closedBall xStar δ,
            ∃ z ∈ P.lowerSet x ∩ Metric.closedBall yStar (η δ),
              P.obj xStar yStar ≤ P.obj x z) := Iff.rfl

/-- At a local minimax point `(xStar, yStar)`, `yStar` is a local maximizer of `P.obj xStar` on
`P.lowerSet xStar`. -/
theorem IsLocalMinimax.isLocalMaxOn {P : ConstrainedMinimax X Y ιH ιG ιh ιg}
    {xStar : X} {yStar : Y} (h : P.IsLocalMinimax xStar yStar) :
    IsLocalMaxOn (P.obj xStar) (P.lowerSet xStar) yStar := by
  obtain ⟨-, -, δ₀, hδ₀, -, -, -, hmax, -⟩ := h
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
  filter_upwards [Metric.closedBall_mem_nhds yStar hδ₀] with y hy hyS
  exact hmax δ₀ ⟨hδ₀, le_rfl⟩ y ⟨hyS, hy⟩

end LocalMinimaxDef

/-! ### 3. Lagrangian and Bridges to `Optimization.NonlinearProgram` -/

section LagrangianAndBridges
variable {X Y ιH ιG ιh ιg : Type*}

/-- Lower-level problem `(P_x)` written as an `Optimization.NonlinearProgram` by negating the
objective and inequality constraints (`min -f(x, y)` subject to `h(x, y) = 0`, `-g(x, y) \ge 0`). -/
def lowerProgram (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) :
    Optimization.NonlinearProgram Y ιh ιg where
  obj := fun y ↦ -P.obj x y
  eqCon := fun i y ↦ P.lowerEq i x y
  ineqCon := fun j y ↦ -P.lowerIneq j x y

@[simp, grind =]
theorem lowerProgram_obj (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (y : Y) :
    (P.lowerProgram x).obj y = -P.obj x y := rfl

@[simp, grind =]
theorem lowerProgram_eqCon (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (i : ιh) (y : Y) :
    (P.lowerProgram x).eqCon i y = P.lowerEq i x y := rfl

@[simp, grind =]
theorem lowerProgram_ineqCon (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (j : ιg) (y : Y) :
    (P.lowerProgram x).ineqCon j y = -P.lowerIneq j x y := rfl

theorem lowerProgram_isFeasible_iff (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (y : Y) :
    (P.lowerProgram x).IsFeasible y ↔ P.lowerFeasible x y := by
  simp [Optimization.NonlinearProgram.isFeasible_iff, lowerFeasible_iff]

@[simp, grind =]
theorem lowerProgram_feasibleSet (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) :
    (P.lowerProgram x).feasibleSet = P.lowerSet x := by
  ext y; simp

@[simp, grind =]
theorem lowerProgram_activeSet (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (y : Y) :
    (P.lowerProgram x).activeSet y = P.lowerActive x y := by
  ext j; simp [Optimization.NonlinearProgram.mem_activeSet_iff]

/-- Upper-level problem minimizing `\varphi : X \to \Re` over `P.upperSet`, phrased as an
`Optimization.NonlinearProgram` by negating `upperIneq`. -/
def upperProgram (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (φ : X → ℝ) :
    Optimization.NonlinearProgram X ιH ιG where
  obj := φ
  eqCon := P.upperEq
  ineqCon := fun i x ↦ -P.upperIneq i x

@[simp, grind =]
theorem upperProgram_obj (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (φ : X → ℝ) (x : X) :
    (P.upperProgram φ).obj x = φ x := rfl

@[simp, grind =]
theorem upperProgram_eqCon (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (φ : X → ℝ) (j : ιH) (x : X) :
    (P.upperProgram φ).eqCon j x = P.upperEq j x := rfl

@[simp, grind =]
theorem upperProgram_ineqCon (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (φ : X → ℝ) (i : ιG) (x : X) :
    (P.upperProgram φ).ineqCon i x = -P.upperIneq i x := rfl

theorem upperProgram_isFeasible_iff (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (φ : X → ℝ) (x : X) :
    (P.upperProgram φ).IsFeasible x ↔ P.upperFeasible x := by
  simp [Optimization.NonlinearProgram.isFeasible_iff, upperFeasible_iff]

@[simp, grind =]
theorem upperProgram_feasibleSet (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (φ : X → ℝ) :
    (P.upperProgram φ).feasibleSet = P.upperSet := by
  ext x; simp

@[simp, grind =]
theorem upperProgram_activeSet (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (φ : X → ℝ) (x : X) :
    (P.upperProgram φ).activeSet x = P.upperActive x := by
  ext i; simp [Optimization.NonlinearProgram.mem_activeSet_iff]

/-- Lower-level Lagrangian `L(x, y, \mu, \lambda) = f(x, y) + \mu^T h(x, y) - \lambda^T g(x, y)`. -/
def lagrangian [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) : ℝ :=
  P.obj x y + (∑ i : ιh, μ i * P.lowerEq i x y) - (∑ j : ιg, lam j * P.lowerIneq j x y)

/-- Definitional unfolding of `ConstrainedMinimax.lagrangian`. -/
theorem lagrangian_def [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) :
    P.lagrangian x y μ lam =
      P.obj x y + (∑ i : ιh, μ i * P.lowerEq i x y) -
        (∑ j : ιg, lam j * P.lowerIneq j x y) := rfl

@[simp, grind =]
theorem lagrangian_apply [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) :
    P.lagrangian x y μ lam =
      P.obj x y + (∑ i : ιh, μ i * P.lowerEq i x y) -
        (∑ j : ιg, lam j * P.lowerIneq j x y) := rfl

/-- The Lagrangian of `P.lowerProgram x` with multipliers `(μ, lam)` equals
`-P.lagrangian x · μ lam`. -/
theorem lowerProgram_lagrangian_eq [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) :
    (P.lowerProgram x).lagrangian y μ lam = -P.lagrangian x y μ lam := by
  simp [Optimization.NonlinearProgram.lagrangian_apply, lagrangian_apply]
  ring

end LagrangianAndBridges

/-! ### 4. Lower-Level KKT, LICQ, Strict Complementarity, Critical Cone, SSOSC, and JUC -/

private lemma linearIndependent_sum_neg_right {ι₁ ι₂ R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (f : ι₁ → M) (g : ι₂ → M) :
    LinearIndependent R (Sum.elim f g) ↔ LinearIndependent R (Sum.elim f (-g)) := by
  suffices ∀ g' : ι₂ → M, LinearIndependent R (Sum.elim f g') →
      LinearIndependent R (Sum.elim f (-g')) from
    ⟨this g, fun h ↦ by simpa [neg_neg] using this (-g) h⟩
  intro g' hg'
  rw [linearIndependent_iff] at hg' ⊢
  intro l hl
  let l' : (ι₁ ⊕ ι₂) →₀ R := Finsupp.onFinset l.support
    (Sum.elim (fun i ↦ l (.inl i)) (fun j ↦ -l (.inr j)))
    (fun x hx ↦ by rw [Finsupp.mem_support_iff]; cases x <;> simpa using hx)
  have hsum : Finsupp.linearCombination R (Sum.elim f g') l' =
      Finsupp.linearCombination R (Sum.elim f (-g')) l := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, l']
    refine Finset.sum_congr (Finset.Subset.antisymm Finsupp.support_onFinset_subset
      fun x hx ↦ ?_) fun x _ ↦ ?_
    · cases x <;> simp_all [Finsupp.mem_support_iff]
    · cases x <;> simp
  have hl' := hg' l' (hsum.trans hl)
  ext x; cases x with
  | inl i => simpa [l'] using congr_fun (congr_arg DFunLike.coe hl') (.inl i)
  | inr j => simpa [l'] using neg_eq_zero.1 (congr_fun (congr_arg DFunLike.coe hl') (.inr j))

section LowerConditions
variable {X Y ιH ιG ιh ιg : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Lower-level KKT conditions for `(P_x)` at `(y, \mu, \lambda)`. -/
def HasLowerKKT [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) : Prop :=
  P.lowerFeasible x y ∧ (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.lowerIneq j x y = 0) ∧
    fderiv ℝ (fun y' ↦ P.lagrangian x y' μ lam) y = 0

/-- Definitional unfolding of `ConstrainedMinimax.HasLowerKKT`. -/
theorem hasLowerKKT_def [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) :
    P.HasLowerKKT x y μ lam =
      (P.lowerFeasible x y ∧ (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.lowerIneq j x y = 0) ∧
        fderiv ℝ (fun y' ↦ P.lagrangian x y' μ lam) y = 0) := rfl

@[simp, grind =]
theorem hasLowerKKT_iff [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {x : X} {y : Y} {μ : ιh → ℝ} {lam : ιg → ℝ} :
    P.HasLowerKKT x y μ lam ↔
      P.lowerFeasible x y ∧ (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.lowerIneq j x y = 0) ∧
        fderiv ℝ (fun y' ↦ P.lagrangian x y' μ lam) y = 0 := Iff.rfl

/-- Bridge between `HasLowerKKT` and `Optimization.NonlinearProgram.IsKKTPoint`. -/
theorem hasLowerKKT_iff_lowerProgram [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg) {x : X} {y : Y} {μ : ιh → ℝ} {lam : ιg → ℝ}
    (hf : DifferentiableAt ℝ (P.obj x) y)
    (hh : ∀ i, DifferentiableAt ℝ (P.lowerEq i x) y)
    (hg : ∀ j, DifferentiableAt ℝ (P.lowerIneq j x) y) :
    P.HasLowerKKT x y μ lam ↔ (P.lowerProgram x).IsKKTPoint y μ lam := by
  rw [hasLowerKKT_iff, (P.lowerProgram x).isKKTPoint_iff_fderiv_lagrangian μ lam
    hf.neg hh (fun j ↦ (hg j).neg)]
  have hL : (fun y' ↦ (P.lowerProgram x).lagrangian y' μ lam) =
      -(fun y' ↦ P.lagrangian x y' μ lam) := funext fun y' ↦ P.lowerProgram_lagrangian_eq x y' μ lam
  rw [hL, show fderiv ℝ (-fun y' ↦ P.lagrangian x y' μ lam) y =
      -fderiv ℝ (fun y' ↦ P.lagrangian x y' μ lam) y from fderiv_fun_neg,
    neg_eq_zero, lowerProgram_isFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact forall_congr' fun j ↦ by simp

/-- Lower-level LICQ for `Y(x)` at `y`. -/
def HasLowerLICQ (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (y : Y) : Prop :=
  LinearIndependent ℝ (Sum.elim
    (fun i : ιh ↦ fderiv ℝ (P.lowerEq i x) y)
    (fun j : {j : ιg // j ∈ P.lowerActive x y} ↦ fderiv ℝ (P.lowerIneq j.1 x) y))

/-- Definitional unfolding of `ConstrainedMinimax.HasLowerLICQ`. -/
theorem hasLowerLICQ_def (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (y : Y) :
    P.HasLowerLICQ x y =
      LinearIndependent ℝ (Sum.elim
        (fun i : ιh ↦ fderiv ℝ (P.lowerEq i x) y)
        (fun j : {j : ιg // j ∈ P.lowerActive x y} ↦ fderiv ℝ (P.lowerIneq j.1 x) y)) := rfl

@[simp, grind =]
theorem hasLowerLICQ_iff (P : ConstrainedMinimax X Y ιH ιG ιh ιg) {x : X} {y : Y} :
    P.HasLowerLICQ x y ↔
      LinearIndependent ℝ (Sum.elim
        (fun i : ιh ↦ fderiv ℝ (P.lowerEq i x) y)
        (fun j : {j : ιg // j ∈ P.lowerActive x y} ↦ fderiv ℝ (P.lowerIneq j.1 x) y)) := Iff.rfl

/-- Bridge between `HasLowerLICQ` and `Optimization.NonlinearProgram.HasLICQ`. -/
theorem hasLowerLICQ_iff_lowerProgram (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (y : Y) :
    P.HasLowerLICQ x y ↔ (P.lowerProgram x).HasLICQ y := by
  rw [hasLowerLICQ_iff, Optimization.NonlinearProgram.hasLICQ_iff]
  let f1 : ιh → StrongDual ℝ Y := fun i ↦ fderiv ℝ (P.lowerEq i x) y
  let g1 : {j : ιg // j ∈ P.lowerActive x y} → StrongDual ℝ Y :=
    fun j ↦ fderiv ℝ (P.lowerIneq j.1 x) y
  let f2 : ιh → StrongDual ℝ Y := fun i ↦ fderiv ℝ ((P.lowerProgram x).eqCon i) y
  let g2 : {j : ιg // (P.lowerProgram x).ineqCon j y = 0} → StrongDual ℝ Y :=
    fun j ↦ fderiv ℝ ((P.lowerProgram x).ineqCon j.1) y
  let e : (ιh ⊕ {j : ιg // j ∈ P.lowerActive x y}) ≃
      (ιh ⊕ {j : ιg // (P.lowerProgram x).ineqCon j y = 0}) :=
    Equiv.sumCongr (Equiv.refl ιh) (Equiv.subtypeEquiv (Equiv.refl ιg) fun j ↦ by simp)
  change LinearIndependent ℝ (Sum.elim f1 g1) ↔ LinearIndependent ℝ (Sum.elim f2 g2)
  rw [linearIndependent_sum_neg_right f1 g1]
  have heq : Sum.elim f1 (-g1) = Sum.elim f2 g2 ∘ e := by
    funext k
    cases k with
    | inl i => rfl
    | inr j =>
      change -fderiv ℝ (P.lowerIneq j.1 x) y = fderiv ℝ (fun z ↦ -P.lowerIneq j.1 x z) y
      exact fderiv_fun_neg.symm
  rw [heq]
  exact ⟨fun h ↦ (linearIndependent_equiv' e rfl).1 h,
    fun h ↦ (linearIndependent_equiv' e rfl).2 h⟩

/-- Bridge between `HasLowerStrictCompl` and
`Optimization.NonlinearProgram.HasStrictComplementarity` at a lower KKT point. -/
theorem HasLowerKKT.hasLowerStrictCompl_iff_lowerProgram [Fintype ιh] [Fintype ιg]
    {P : ConstrainedMinimax X Y ιH ιG ιh ιg} {x : X} {y : Y} {μ : ιh → ℝ} {lam : ιg → ℝ}
    (hkkt : P.HasLowerKKT x y μ lam) :
    P.HasLowerStrictCompl x y lam ↔ (P.lowerProgram x).HasStrictComplementarity y lam := by
  rw [hasLowerStrictCompl_iff, Optimization.NonlinearProgram.hasStrictComplementarity_iff]
  have hfeas := hkkt.1
  refine ⟨fun h j hj ↦ ?_, fun h j ↦ ?_⟩
  · have hjeq : P.lowerIneq j x y = 0 := by
      simpa [lowerProgram_activeSet, mem_lowerActive_iff] using hj
    linarith [h j]
  · by_cases hj : j ∈ P.lowerActive x y
    · have hpos := h j (by simpa [lowerProgram_activeSet] using hj)
      rw [mem_lowerActive_iff] at hj; linarith
    · have hlt : P.lowerIneq j x y < 0 := lt_of_le_of_ne (hfeas.2 j) hj
      linarith [hkkt.2.1 j]

/-- Lower-level critical cone `C_x(y)` for maximizing `f(x, \cdot)` over `Y(x)`:
`J_y h(x, y) d = 0`, `\nabla_y g_j(x, y) d \le 0` (`j \in I_x(y)`), and
`\nabla_y f(x, y) d \ge 0`. -/
def lowerCriticalCone (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (y : Y) : Set Y :=
  {d | (∀ i, fderiv ℝ (P.lowerEq i x) y d = 0) ∧
    (∀ j ∈ P.lowerActive x y, fderiv ℝ (P.lowerIneq j x) y d ≤ 0) ∧
    0 ≤ fderiv ℝ (P.obj x) y d}

/-- Definitional unfolding of `ConstrainedMinimax.lowerCriticalCone`. -/
theorem lowerCriticalCone_def (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (y : Y) :
    P.lowerCriticalCone x y = {d | (∀ i, fderiv ℝ (P.lowerEq i x) y d = 0) ∧
      (∀ j ∈ P.lowerActive x y, fderiv ℝ (P.lowerIneq j x) y d ≤ 0) ∧
      0 ≤ fderiv ℝ (P.obj x) y d} := rfl

@[simp, grind =]
theorem mem_lowerCriticalCone_iff (P : ConstrainedMinimax X Y ιH ιG ιh ιg) {x : X} {y d : Y} :
    d ∈ P.lowerCriticalCone x y ↔
      (∀ i, fderiv ℝ (P.lowerEq i x) y d = 0) ∧
      (∀ j ∈ P.lowerActive x y, fderiv ℝ (P.lowerIneq j x) y d ≤ 0) ∧
      0 ≤ fderiv ℝ (P.obj x) y d := Iff.rfl

/-- Literal critical-cone expression from `\label{def:Jac}` (using `≤ 0` on `∇_y f(x, y) d`),
retained solely to formalize the source erratum counterexample. -/
def lowerCriticalConeLiteral (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (y : Y) : Set Y :=
  {d | (∀ i, fderiv ℝ (P.lowerEq i x) y d = 0) ∧
    (∀ j ∈ P.lowerActive x y, fderiv ℝ (P.lowerIneq j x) y d ≤ 0) ∧
    fderiv ℝ (P.obj x) y d ≤ 0}

/-- Definitional unfolding of `ConstrainedMinimax.lowerCriticalConeLiteral`. -/
theorem lowerCriticalConeLiteral_def (P : ConstrainedMinimax X Y ιH ιG ιh ιg) (x : X) (y : Y) :
    P.lowerCriticalConeLiteral x y = {d | (∀ i, fderiv ℝ (P.lowerEq i x) y d = 0) ∧
      (∀ j ∈ P.lowerActive x y, fderiv ℝ (P.lowerIneq j x) y d ≤ 0) ∧
      fderiv ℝ (P.obj x) y d ≤ 0} := rfl

@[simp, grind =]
theorem mem_lowerCriticalConeLiteral_iff (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {x : X} {y d : Y} :
    d ∈ P.lowerCriticalConeLiteral x y ↔
      (∀ i, fderiv ℝ (P.lowerEq i x) y d = 0) ∧
      (∀ j ∈ P.lowerActive x y, fderiv ℝ (P.lowerIneq j x) y d ≤ 0) ∧
      fderiv ℝ (P.obj x) y d ≤ 0 := Iff.rfl

/-- At a lower KKT point with strict complementarity, `lowerCriticalCone` coincides with the
active constraint kernel `(P.lowerProgram x).activeKernel y`. -/
theorem HasLowerKKT.lowerCriticalCone_eq_activeKernel [Fintype ιh] [Fintype ιg]
    {P : ConstrainedMinimax X Y ιH ιG ιh ιg} {x : X} {y : Y} {μ : ιh → ℝ} {lam : ιg → ℝ}
    (hkkt : P.HasLowerKKT x y μ lam) (hstrict : P.HasLowerStrictCompl x y lam)
    (hf : DifferentiableAt ℝ (P.obj x) y)
    (hh : ∀ i, DifferentiableAt ℝ (P.lowerEq i x) y)
    (hg : ∀ j, DifferentiableAt ℝ (P.lowerIneq j x) y) :
    P.lowerCriticalCone x y = ((P.lowerProgram x).activeKernel y : Set Y) := by
  classical
  have hfderiv_L : fderiv ℝ (P.obj x) y =
      -(∑ i : ιh, μ i • fderiv ℝ (P.lowerEq i x) y) +
        (∑ j : ιg, lam j • fderiv ℝ (P.lowerIneq j x) y) := by
    have hdf : HasFDerivAt (fun y' ↦ P.lagrangian x y' μ lam)
        (fderiv ℝ (P.obj x) y + (∑ i : ιh, μ i • fderiv ℝ (P.lowerEq i x) y) -
          (∑ j : ιg, lam j • fderiv ℝ (P.lowerIneq j x) y)) y := by
      refine (hf.hasFDerivAt.add (HasFDerivAt.fun_sum fun i _ ↦ ?_)).sub
        (HasFDerivAt.fun_sum fun j _ ↦ ?_)
      · exact (hh i).hasFDerivAt.const_mul (μ i)
      · exact (hg j).hasFDerivAt.const_mul (lam j)
    have hz : fderiv ℝ (P.obj x) y + (∑ i : ιh, μ i • fderiv ℝ (P.lowerEq i x) y) -
        (∑ j : ιg, lam j • fderiv ℝ (P.lowerIneq j x) y) = 0 := by
      rw [← hdf.fderiv]; exact hkkt.2.2.2
    rw [sub_eq_zero] at hz
    ext v
    have hv := congr_arg (fun L : StrongDual ℝ Y ↦ L v) hz
    simp only [add_apply, neg_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_apply, smul_eq_mul] at hv ⊢
    linarith
  have hk_mem_f : ∀ d : Y, (∀ i, fderiv ℝ (P.lowerEq i x) y d = 0) →
      fderiv ℝ (P.obj x) y d = ∑ j : ιg, lam j * fderiv ℝ (P.lowerIneq j x) y d := by
    intro d hd
    rw [hfderiv_L]
    simp only [add_apply, neg_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_apply, smul_eq_mul]
    have hsum0 : ∑ i : ιh, μ i * fderiv ℝ (P.lowerEq i x) y d = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hd i, mul_zero]
    linarith
  have hinact_zero : ∀ j, j ∉ P.lowerActive x y → lam j = 0 := fun j hj ↦
    (mul_eq_zero.1 (hkkt.2.2.1 j)).resolve_right hj
  ext d
  simp only [mem_lowerCriticalCone_iff, SetLike.mem_coe,
    Optimization.NonlinearProgram.mem_activeKernel_iff, lowerProgram_activeSet]
  constructor
  · rintro ⟨hdh, hdg, hdf⟩
    refine ⟨hdh, fun j hj ↦ ?_⟩
    have hsum := hk_mem_f d hdh
    have hnonpos : ∀ k : ιg, lam k * fderiv ℝ (P.lowerIneq k x) y d ≤ 0 := fun k ↦ by
      by_cases hk : k ∈ P.lowerActive x y
      · exact mul_nonpos_of_nonneg_of_nonpos (hkkt.2.1 k) (hdg k hk)
      · rw [hinact_zero k hk, zero_mul]
    have hle : ∑ k : ιg, lam k * fderiv ℝ (P.lowerIneq k x) y d ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ hnonpos k
    have heq0 : ∑ k : ιg, lam k * fderiv ℝ (P.lowerIneq k x) y d = 0 :=
      le_antisymm hle (hsum ▸ hdf)
    have hterm : lam j * fderiv ℝ (P.lowerIneq j x) y d = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (f := fun k : ιg ↦ -(lam k * fderiv ℝ (P.lowerIneq k x) y d))
        (fun k _ ↦ neg_nonneg.2 (hnonpos k))).1 (by simp [heq0]) j (Finset.mem_univ j)
      exact neg_eq_zero.1 this
    have hlam_pos : 0 < lam j := by
      have hja := (mem_lowerActive_iff P).1 hj
      linarith [hstrict j]
    have hdj : fderiv ℝ (P.lowerIneq j x) y d = 0 := (mul_eq_zero.1 hterm).resolve_left hlam_pos.ne'
    have hneg : fderiv ℝ ((P.lowerProgram x).ineqCon j) y = -fderiv ℝ (P.lowerIneq j x) y := by
      change fderiv ℝ (fun y' ↦ -P.lowerIneq j x y') y = _; exact fderiv_fun_neg
    rw [hneg, neg_apply, hdj, neg_zero]
  · rintro ⟨hdh, hdg⟩
    have hdg0 : ∀ j ∈ P.lowerActive x y, fderiv ℝ (P.lowerIneq j x) y d = 0 := fun j hj ↦ by
      have h1 := hdg j hj
      have hneg : fderiv ℝ ((P.lowerProgram x).ineqCon j) y = -fderiv ℝ (P.lowerIneq j x) y := by
        change fderiv ℝ (fun y' ↦ -P.lowerIneq j x y') y = _; exact fderiv_fun_neg
      rw [hneg, neg_apply, neg_eq_zero] at h1
      exact h1
    refine ⟨hdh, fun j hj ↦ (hdg0 j hj).le, ?_⟩
    rw [hk_mem_f d hdh]
    exact le_of_eq (Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : j ∈ P.lowerActive x y
      · rw [hdg0 j hj, mul_zero]
      · rw [hinact_zero j hj, zero_mul]).symm

/-- Lower-level second-order sufficient optimality condition (strict negative definiteness on
nonzero critical directions). -/
def HasLowerSSOSC [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) : Prop :=
  ∀ d ∈ P.lowerCriticalCone x y, d ≠ 0 →
    fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian x z μ lam) y') y d d < 0

/-- Definitional unfolding of `ConstrainedMinimax.HasLowerSSOSC`. -/
theorem hasLowerSSOSC_def [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) :
    P.HasLowerSSOSC x y μ lam =
      (∀ d ∈ P.lowerCriticalCone x y, d ≠ 0 →
        fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian x z μ lam) y') y d d < 0) := rfl

@[simp, grind =]
theorem hasLowerSSOSC_iff [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {x : X} {y : Y} {μ : ιh → ℝ} {lam : ιg → ℝ} :
    P.HasLowerSSOSC x y μ lam ↔
      ∀ d ∈ P.lowerCriticalCone x y, d ≠ 0 →
        fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian x z μ lam) y') y d d < 0 := Iff.rfl

/-- Bridge between `HasLowerSSOSC` and `Optimization.NonlinearProgram.HasSSOSC` under lower KKT
and strict complementarity. -/
theorem HasLowerKKT.hasLowerSSOSC_iff_lowerProgram [Fintype ιh] [Fintype ιg]
    {P : ConstrainedMinimax X Y ιH ιG ιh ιg} {x : X} {y : Y} {μ : ιh → ℝ} {lam : ιg → ℝ}
    (hkkt : P.HasLowerKKT x y μ lam) (hstrict : P.HasLowerStrictCompl x y lam)
    (hf : DifferentiableAt ℝ (P.obj x) y)
    (hh : ∀ i, DifferentiableAt ℝ (P.lowerEq i x) y)
    (hg : ∀ j, DifferentiableAt ℝ (P.lowerIneq j x) y) :
    P.HasLowerSSOSC x y μ lam ↔ (P.lowerProgram x).HasSSOSC y μ lam := by
  rw [hasLowerSSOSC_iff, Optimization.NonlinearProgram.hasSSOSC_iff,
    hkkt.lowerCriticalCone_eq_activeKernel hstrict hf hh hg]
  have hL : (fun z ↦ (P.lowerProgram x).lagrangian z μ lam) =
      -(fun z ↦ P.lagrangian x z μ lam) := funext fun z ↦ P.lowerProgram_lagrangian_eq x z μ lam
  have hd : ∀ d : Y, (P.lowerProgram x).lagrangianSecondDeriv y μ lam d d =
      -fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian x z μ lam) y') y d d := fun d ↦ by
    rw [Optimization.NonlinearProgram.lagrangianSecondDeriv_apply]
    have hfd : (fun y' ↦ fderiv ℝ (fun z ↦ (P.lowerProgram x).lagrangian z μ lam) y') =
        fun y' ↦ -fderiv ℝ (fun z ↦ P.lagrangian x z μ lam) y' := by
      ext y' v
      have hn : fderiv ℝ (fun z ↦ (P.lowerProgram x).lagrangian z μ lam) y' =
          -fderiv ℝ (fun z ↦ P.lagrangian x z μ lam) y' := by
        rw [hL]; exact fderiv_fun_neg
      rw [hn]
    have hfd2 : fderiv ℝ (fun y' ↦ -fderiv ℝ (fun z ↦ P.lagrangian x z μ lam) y') y =
        -fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian x z μ lam) y') y := fderiv_fun_neg
    rw [hfd, hfd2, neg_apply, neg_apply]
  refine forall₂_congr fun d _ ↦ forall_congr' fun _ ↦ ?_
  rw [hd d]; constructor <;> intro h <;> linarith

/-- Lower-level Jacobian uniqueness conditions for `(P_x)` at
`(y, \mu, \lambda)`. -/
def HasLowerJUC [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) : Prop :=
  P.HasLowerKKT x y μ lam ∧ P.HasLowerLICQ x y ∧
    P.HasLowerStrictCompl x y lam ∧ P.HasLowerSSOSC x y μ lam

/-- Definitional unfolding of `ConstrainedMinimax.HasLowerJUC`. -/
theorem hasLowerJUC_def [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (y : Y) (μ : ιh → ℝ) (lam : ιg → ℝ) :
    P.HasLowerJUC x y μ lam =
      (P.HasLowerKKT x y μ lam ∧ P.HasLowerLICQ x y ∧
        P.HasLowerStrictCompl x y lam ∧ P.HasLowerSSOSC x y μ lam) := rfl

@[simp, grind =]
theorem hasLowerJUC_iff [Fintype ιh] [Fintype ιg] (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {x : X} {y : Y} {μ : ιh → ℝ} {lam : ιg → ℝ} :
    P.HasLowerJUC x y μ lam ↔
      P.HasLowerKKT x y μ lam ∧ P.HasLowerLICQ x y ∧
        P.HasLowerStrictCompl x y lam ∧ P.HasLowerSSOSC x y μ lam := Iff.rfl

end LowerConditions

end ConstrainedMinimax

end Papers.arxiv_2111_05680
