module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radoslaw Pytlak, Damian Suski, "Numerical
   procedure for optimal control of hybrid systems with sliding modes, Part I",
   arXiv:2101.05829, https://arxiv.org/abs/2101.05829. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Exact Penalty Method, Direction-Finding QP Subproblem, and Line Search

Formalization of the exact penalty function $\bar{F}_c(u)$, the symmetric positive-definite
metric condition, the quadratic direction-finding subproblem $\mathbf{P}_c(u)$, the descent
function $\sigma_c^H(u)$, the penalty test function $t_c(u)$, and finite termination of both the
penalty-parameter update and the Armijo step-size rule from Section 4 (`sec_calcOptimalControlPI`)
of Pytlak and Suski (`arXiv:2101.05829`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_05829

open Filter Topology

/-! ### Constraint Violation Measure and Exact Penalty Function -/

/-- The constraint violation measure
$$M(u) = \max\Big[0, \max_{i \in E} |g^1_i(u)|, \max_{j \in I} g^2_j(u)\Big]$$
for equality constraint residuals `g1 : ιE → ℝ` and inequality constraint residuals `g2 : ιI → ℝ`.
Using `Finset.fold max 0` handles empty index sets without auxiliary `Nonempty` hypotheses. -/
@[expose]
def constraintViolation {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (g1 : ιE → ℝ) (g2 : ιI → ℝ) : ℝ :=
  max (Finset.univ.fold max (0 : ℝ) (fun i ↦ |g1 i|))
    (Finset.univ.fold max (0 : ℝ) g2)

/-- Unapplied definitional equation for `constraintViolation`. -/
theorem constraintViolation_def {ιE ιI : Type*} [Fintype ιE] [Fintype ιI] :
    (constraintViolation : (ιE → ℝ) → (ιI → ℝ) → ℝ) = fun g1 g2 ↦
      max (Finset.univ.fold max (0 : ℝ) (fun i ↦ |g1 i|))
        (Finset.univ.fold max (0 : ℝ) g2) :=
  rfl

private theorem fold_max_zero_le_iff {α : Type*} (s : Finset α) (f : α → ℝ) (β : ℝ) :
    s.fold max (0 : ℝ) f ≤ β ↔ 0 ≤ β ∧ ∀ i ∈ s, f i ≤ β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, max_le_iff, ih]
    constructor
    · rintro ⟨hfa, h0, hs⟩
      refine ⟨h0, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hfa
      · exact hs i his
    · rintro ⟨h0, hall⟩
      exact ⟨hall a (Finset.mem_insert_self a s), h0,
        fun i his ↦ hall i (Finset.mem_insert_of_mem his)⟩

/-- Upper-bound characterization of `constraintViolation`:
`constraintViolation g1 g2 ≤ β` if and only if `0 ≤ β`, `|g1 i| ≤ β` for all `i`, and `g2 j ≤ β`
for all `j`. -/
theorem constraintViolation_le_iff {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (g1 : ιE → ℝ) (g2 : ιI → ℝ) (β : ℝ) :
    constraintViolation g1 g2 ≤ β ↔
      0 ≤ β ∧ (∀ i, |g1 i| ≤ β) ∧ (∀ j, g2 j ≤ β) := by
  classical
  unfold constraintViolation
  rw [max_le_iff, fold_max_zero_le_iff, fold_max_zero_le_iff]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · rintro ⟨⟨h0, h1⟩, ⟨_, h2⟩⟩
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨h0, h1⟩, ⟨h0, h2⟩⟩

/-- The constraint violation measure is always nonnegative. -/
theorem constraintViolation_nonneg {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (g1 : ιE → ℝ) (g2 : ιI → ℝ) :
    0 ≤ constraintViolation g1 g2 :=
  ((constraintViolation_le_iff g1 g2 _).mp le_rfl).1

/-- Each equality residual magnitude is bounded by `constraintViolation`. -/
theorem abs_le_constraintViolation {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (g1 : ιE → ℝ) (g2 : ιI → ℝ) (i : ιE) :
    |g1 i| ≤ constraintViolation g1 g2 :=
  ((constraintViolation_le_iff g1 g2 _).mp le_rfl).2.1 i

/-- Each inequality residual is bounded by `constraintViolation`. -/
theorem le_constraintViolation {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (g1 : ιE → ℝ) (g2 : ιI → ℝ) (j : ιI) :
    g2 j ≤ constraintViolation g1 g2 :=
  ((constraintViolation_le_iff g1 g2 _).mp le_rfl).2.2 j

/-- `constraintViolation g1 g2 = 0` if and only if all equality constraints vanish and all
inequality constraints are nonpositive. -/
theorem constraintViolation_eq_zero_iff {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (g1 : ιE → ℝ) (g2 : ιI → ℝ) :
    constraintViolation g1 g2 = 0 ↔ (∀ i, g1 i = 0) ∧ (∀ j, g2 j ≤ 0) := by
  rw [le_antisymm_iff]
  simp only [constraintViolation_nonneg, and_true, constraintViolation_le_iff, le_refl, true_and,
    abs_nonpos_iff]

/-- Monotonicity of `constraintViolation` with respect to residual bounds. -/
theorem constraintViolation_mono {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    {g1 g1' : ιE → ℝ} {g2 g2' : ιI → ℝ}
    (h1 : ∀ i, |g1 i| ≤ |g1' i|) (h2 : ∀ j, g2 j ≤ g2' j) :
    constraintViolation g1 g2 ≤ constraintViolation g1' g2' := by
  rw [constraintViolation_le_iff]
  refine ⟨constraintViolation_nonneg g1' g2', fun i ↦ ?_, fun j ↦ ?_⟩
  · exact (h1 i).trans (abs_le_constraintViolation g1' g2' i)
  · exact (h2 j).trans (le_constraintViolation g1' g2' j)

private theorem continuous_fold_max_zero {α X : Type*} [TopologicalSpace X] (s : Finset α)
    {f : X → α → ℝ} (hf : ∀ i ∈ s, Continuous (fun x ↦ f x i)) :
    Continuous (fun x ↦ s.fold max (0 : ℝ) (f x)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | @insert a s ha ih =>
    have h1 : Continuous (fun x ↦ f x a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x ↦ s.fold max (0 : ℝ) (f x)) :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.fold_insert ha] using h1.max h2

/-- Continuity of `u ↦ constraintViolation (g1 u) (g2 u)` when each constraint component is
continuous. -/
theorem continuous_constraintViolation {X ιE ιI : Type*} [TopologicalSpace X]
    [Fintype ιE] [Fintype ιI] {g1 : X → ιE → ℝ} {g2 : X → ιI → ℝ}
    (hg1 : ∀ i, Continuous (fun x ↦ g1 x i)) (hg2 : ∀ j, Continuous (fun x ↦ g2 x j)) :
    Continuous (fun x ↦ constraintViolation (g1 x) (g2 x)) := by
  classical
  unfold constraintViolation
  refine Continuous.max ?_ ?_
  · exact continuous_fold_max_zero Finset.univ (fun i _ ↦ (hg1 i).abs)
  · exact continuous_fold_max_zero Finset.univ (fun j _ ↦ hg2 j)

/-- The exact penalty function
$$\bar{F}_c(u) = \bar{F}_0(u) + c \, M(u)$$
with penalty parameter `c : ℝ`. -/
@[expose]
def exactPenalty {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (F0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (g1 : EuclideanSpace ℝ (Fin d) → ιE → ℝ)
    (g2 : EuclideanSpace ℝ (Fin d) → ιI → ℝ)
    (c : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  F0 u + c * constraintViolation (g1 u) (g2 u)

/-- Unapplied definitional equation for `exactPenalty`. -/
theorem exactPenalty_def {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI] :
    (exactPenalty : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ιE → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ιI → ℝ) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) =
      fun F0 g1 g2 c u ↦ F0 u + c * constraintViolation (g1 u) (g2 u) :=
  rfl

/-- Pointwise evaluation of `exactPenalty`. -/
@[simp]
theorem exactPenalty_apply {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (F0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (g1 : EuclideanSpace ℝ (Fin d) → ιE → ℝ)
    (g2 : EuclideanSpace ℝ (Fin d) → ιI → ℝ)
    (c : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    exactPenalty F0 g1 g2 c u = F0 u + c * constraintViolation (g1 u) (g2 u) :=
  rfl

/-- At any feasible control `u`, the exact penalty function coincides with the objective `F0 u`. -/
theorem exactPenalty_eq_of_feasible {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (F0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (g1 : EuclideanSpace ℝ (Fin d) → ιE → ℝ)
    (g2 : EuclideanSpace ℝ (Fin d) → ιI → ℝ)
    (c : ℝ) {u : EuclideanSpace ℝ (Fin d)}
    (hfeas : (∀ i, g1 u i = 0) ∧ (∀ j, g2 u j ≤ 0)) :
    exactPenalty F0 g1 g2 c u = F0 u := by
  rw [exactPenalty_apply, (constraintViolation_eq_zero_iff (g1 u) (g2 u)).mpr hfeas, mul_zero,
    add_zero]

/-- For `0 ≤ c`, the exact penalty function majorizes the objective `F0 u` everywhere. -/
theorem exactPenalty_ge_objective {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (F0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (g1 : EuclideanSpace ℝ (Fin d) → ιE → ℝ)
    (g2 : EuclideanSpace ℝ (Fin d) → ιI → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (u : EuclideanSpace ℝ (Fin d)) :
    F0 u ≤ exactPenalty F0 g1 g2 c u := by
  rw [exactPenalty_apply]
  exact le_add_of_nonneg_right (mul_nonneg hc (constraintViolation_nonneg (g1 u) (g2 u)))

/-! ### Positive-Definite Symmetric Metric Condition -/

/-- Uniform coercivity and symmetry condition for the quasi-Newton metric operator `H`:
`0 < ν₁ ≤ ν₂`, `⟪H u, v⟫ = ⟪u, H v⟫`, and `ν₁ ‖w‖² ≤ ⟪w, H w⟫ ≤ ν₂ ‖w‖²` for all `w`. -/
@[expose]
def IsCoerciveSymmetricMetric {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (ν₁ ν₂ : ℝ) : Prop :=
  0 < ν₁ ∧ ν₁ ≤ ν₂ ∧
    (∀ u v : EuclideanSpace ℝ (Fin d), inner ℝ (H u) v = inner ℝ u (H v)) ∧
    ∀ w : EuclideanSpace ℝ (Fin d),
      ν₁ * ‖w‖ ^ 2 ≤ inner ℝ w (H w) ∧ inner ℝ w (H w) ≤ ν₂ * ‖w‖ ^ 2

/-- Nonnegativity of the quadratic form `⟪w, H w⟫` under `IsCoerciveSymmetricMetric`. -/
theorem IsCoerciveSymmetricMetric.quad_nonneg {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} {ν₁ ν₂ : ℝ}
    (hH : IsCoerciveSymmetricMetric H ν₁ ν₂) (w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ inner ℝ w (H w) := by
  rcases hH with ⟨hν₁, _, _, hbound⟩
  exact le_trans (mul_nonneg (le_of_lt hν₁) (sq_nonneg _)) (hbound w).1

/-- Definite vanishing of `⟪w, H w⟫` under `IsCoerciveSymmetricMetric`. -/
theorem IsCoerciveSymmetricMetric.quad_eq_zero_iff {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} {ν₁ ν₂ : ℝ}
    (hH : IsCoerciveSymmetricMetric H ν₁ ν₂) (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ w (H w) = 0 ↔ w = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  rcases hH with ⟨hν₁, _, _, hbound⟩
  have hle : ν₁ * ‖w‖ ^ 2 ≤ 0 := by linarith [(hbound w).1]
  have hsq : ‖w‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hν₁
  have hnorm : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
  exact norm_eq_zero.mp hnorm

/-- Parallelogram identity for the quadratic form `w ↦ ⟪w, H w⟫`. -/
theorem IsCoerciveSymmetricMetric.quad_parallelogram {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} {ν₁ ν₂ : ℝ}
    (_hH : IsCoerciveSymmetricMetric H ν₁ ν₂) (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (u + v) (H (u + v)) + inner ℝ (u - v) (H (u - v)) =
      2 * (inner ℝ u (H u) + inner ℝ v (H v)) := by
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  ring

/-- Strong midpoint convexity of the quadratic form `w ↦ ⟪w, H w⟫`. -/
theorem IsCoerciveSymmetricMetric.quad_strong_midpoint {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} {ν₁ ν₂ : ℝ}
    (hH : IsCoerciveSymmetricMetric H ν₁ ν₂) (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ ((1 / 2 : ℝ) • (u + v)) (H ((1 / 2 : ℝ) • (u + v))) +
        (ν₁ / 4) * ‖u - v‖ ^ 2 ≤
      (1 / 2 : ℝ) * inner ℝ u (H u) + (1 / 2 : ℝ) * inner ℝ v (H v) := by
  have hpar := hH.quad_parallelogram u v
  rcases hH with ⟨_, _, _, hbound⟩
  have hdiff := (hbound (u - v)).1
  have hsmul : inner ℝ ((1 / 2 : ℝ) • (u + v)) (H ((1 / 2 : ℝ) • (u + v))) =
      (1 / 4 : ℝ) * inner ℝ (u + v) (H (u + v)) := by
    simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  linarith

/-! ### Direction-Finding QP Subproblem $\mathbf{P}_c(u)$ -/

/-- Linearized constraint violation along a direction `w`:
$$\max\Big[0, \max_{i \in E} |g^1_i + \langle \nabla g^1_i, w \rangle|,
\max_{j \in I} (g^2_j + \langle \nabla g^2_j, w \rangle)\Big].$$ -/
@[expose]
def linConstraintViolation {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  constraintViolation (fun i ↦ g1 i + inner ℝ (dg1 i) w) (fun j ↦ g2 j + inner ℝ (dg2 j) w)

/-- At `w = 0`, `linConstraintViolation` reduces to `constraintViolation g1 g2`. -/
@[simp]
theorem linConstraintViolation_zero {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d)) :
    linConstraintViolation g1 dg1 g2 dg2 0 = constraintViolation g1 g2 := by
  simp [linConstraintViolation]

/-- `linConstraintViolation` is always nonnegative. -/
theorem linConstraintViolation_nonneg {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ linConstraintViolation g1 dg1 g2 dg2 w :=
  constraintViolation_nonneg _ _

/-- Convexity of `linConstraintViolation` on `EuclideanSpace ℝ (Fin d)`. -/
theorem linConstraintViolation_convex {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    linConstraintViolation g1 dg1 g2 dg2 (a • u + b • v) ≤
      a * linConstraintViolation g1 dg1 g2 dg2 u +
        b * linConstraintViolation g1 dg1 g2 dg2 v := by
  unfold linConstraintViolation
  rw [constraintViolation_le_iff]
  set βu := linConstraintViolation g1 dg1 g2 dg2 u
  set βv := linConstraintViolation g1 dg1 g2 dg2 v
  have hβu : 0 ≤ βu := linConstraintViolation_nonneg g1 dg1 g2 dg2 u
  have hβv : 0 ≤ βv := linConstraintViolation_nonneg g1 dg1 g2 dg2 v
  refine ⟨add_nonneg (mul_nonneg ha hβu) (mul_nonneg hb hβv), fun i ↦ ?_, fun j ↦ ?_⟩
  · have hlin : g1 i + inner ℝ (dg1 i) (a • u + b • v) =
        a * (g1 i + inner ℝ (dg1 i) u) + b * (g1 i + inner ℝ (dg1 i) v) := by
      simp only [inner_add_right, inner_smul_right]
      calc
        g1 i + (a * inner ℝ (dg1 i) u + b * inner ℝ (dg1 i) v)
            = (a + b) * g1 i + a * inner ℝ (dg1 i) u + b * inner ℝ (dg1 i) v := by rw [hab]; ring
        _ = a * (g1 i + inner ℝ (dg1 i) u) + b * (g1 i + inner ℝ (dg1 i) v) := by ring
    have hi_u : |g1 i + inner ℝ (dg1 i) u| ≤ βu :=
      abs_le_constraintViolation (fun k ↦ g1 k + inner ℝ (dg1 k) u)
        (fun k ↦ g2 k + inner ℝ (dg2 k) u) i
    have hi_v : |g1 i + inner ℝ (dg1 i) v| ≤ βv :=
      abs_le_constraintViolation (fun k ↦ g1 k + inner ℝ (dg1 k) v)
        (fun k ↦ g2 k + inner ℝ (dg2 k) v) i
    calc
      |g1 i + inner ℝ (dg1 i) (a • u + b • v)|
          = |a * (g1 i + inner ℝ (dg1 i) u) + b * (g1 i + inner ℝ (dg1 i) v)| := by rw [hlin]
      _ ≤ |a * (g1 i + inner ℝ (dg1 i) u)| + |b * (g1 i + inner ℝ (dg1 i) v)| := abs_add_le _ _
      _ = a * |g1 i + inner ℝ (dg1 i) u| + b * |g1 i + inner ℝ (dg1 i) v| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * βu + b * βv := add_le_add (mul_le_mul_of_nonneg_left hi_u ha)
        (mul_le_mul_of_nonneg_left hi_v hb)
  · have hlin : g2 j + inner ℝ (dg2 j) (a • u + b • v) =
        a * (g2 j + inner ℝ (dg2 j) u) + b * (g2 j + inner ℝ (dg2 j) v) := by
      simp only [inner_add_right, inner_smul_right]
      calc
        g2 j + (a * inner ℝ (dg2 j) u + b * inner ℝ (dg2 j) v)
            = (a + b) * g2 j + a * inner ℝ (dg2 j) u + b * inner ℝ (dg2 j) v := by rw [hab]; ring
        _ = a * (g2 j + inner ℝ (dg2 j) u) + b * (g2 j + inner ℝ (dg2 j) v) := by ring
    have hj_u : g2 j + inner ℝ (dg2 j) u ≤ βu :=
      le_constraintViolation (fun k ↦ g1 k + inner ℝ (dg1 k) u)
        (fun k ↦ g2 k + inner ℝ (dg2 k) u) j
    have hj_v : g2 j + inner ℝ (dg2 j) v ≤ βv :=
      le_constraintViolation (fun k ↦ g1 k + inner ℝ (dg1 k) v)
        (fun k ↦ g2 k + inner ℝ (dg2 k) v) j
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left hj_u ha) (mul_le_mul_of_nonneg_left hj_v hb)

/-- Epigraph feasibility condition for `(w, β)` in the direction-finding QP subproblem
$\mathbf{P}_c(u)$. -/
@[expose]
def IsQPSubproblemFeasible {d : ℕ} {ιE ιI : Type*}
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) : Prop :=
  0 ≤ β ∧ (∀ i, |g1 i + inner ℝ (dg1 i) w| ≤ β) ∧ (∀ j, g2 j + inner ℝ (dg2 j) w ≤ β)

/-- Epigraph feasibility `(w, β)` holds if and only if `linConstraintViolation g1 dg1 g2 dg2 w ≤ β`.
-/
theorem isQPSubproblemFeasible_iff {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    IsQPSubproblemFeasible g1 dg1 g2 dg2 w β ↔ linConstraintViolation g1 dg1 g2 dg2 w ≤ β :=
  (constraintViolation_le_iff _ _ β).symm

/-- When at least one equality constraint is present (`Nonempty ιE`), nonnegativity `0 ≤ β`
follows automatically from the linearized constraint inequalities. -/
theorem isQPSubproblemFeasible_of_nonempty_eq {d : ℕ} {ιE ιI : Type*} [Nonempty ιE]
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    {w : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    (h1 : ∀ i, |g1 i + inner ℝ (dg1 i) w| ≤ β)
    (h2 : ∀ j, g2 j + inner ℝ (dg2 j) w ≤ β) :
    IsQPSubproblemFeasible g1 dg1 g2 dg2 w β := by
  obtain ⟨i₀⟩ := ‹Nonempty ιE›
  exact ⟨(abs_nonneg _).trans (h1 i₀), h1, h2⟩

/-- Epigraph objective $\langle \nabla \bar{F}_0(u), w \rangle + c \beta + \frac{1}{2} w^T H w$
of the direction-finding subproblem $\mathbf{P}_c(u)$. -/
@[expose]
def qpEpigraphObj {d : ℕ} (dF0 : EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) : ℝ :=
  inner ℝ dF0 w + c * β + (1 / 2 : ℝ) * inner ℝ w (H w)

/-- Reduced QP objective over `EuclideanSpace ℝ (Fin d)` obtained by eliminating `β` at its
exact lower bound `linConstraintViolation g1 dg1 g2 dg2 w`. -/
@[expose]
def qpReducedObj {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (dF0 : EuclideanSpace ℝ (Fin d))
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ dF0 w + c * linConstraintViolation g1 dg1 g2 dg2 w + (1 / 2 : ℝ) * inner ℝ w (H w)

/-- At `w = 0`, `qpReducedObj` evaluates to `c * constraintViolation g1 g2`. -/
@[simp]
theorem qpReducedObj_zero {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (dF0 : EuclideanSpace ℝ (Fin d))
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (c : ℝ) :
    qpReducedObj dF0 g1 dg1 g2 dg2 H c 0 = c * constraintViolation g1 g2 := by
  simp [qpReducedObj]

/-- For `0 ≤ c`, `qpReducedObj` lower-bounds `qpEpigraphObj` at every feasible `(w, β)`. -/
theorem qpReducedObj_le_qpEpigraphObj {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (dF0 : EuclideanSpace ℝ (Fin d))
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 ≤ c) {w : EuclideanSpace ℝ (Fin d)} {β : ℝ}
    (hfeas : IsQPSubproblemFeasible g1 dg1 g2 dg2 w β) :
    qpReducedObj dF0 g1 dg1 g2 dg2 H c w ≤ qpEpigraphObj dF0 H c w β := by
  have hle : linConstraintViolation g1 dg1 g2 dg2 w ≤ β :=
    (isQPSubproblemFeasible_iff g1 dg1 g2 dg2 w β).mp hfeas
  unfold qpReducedObj qpEpigraphObj
  gcongr

/-- At `β = linConstraintViolation g1 dg1 g2 dg2 w`, `qpEpigraphObj` equals `qpReducedObj`. -/
theorem qpReducedObj_eq_qpEpigraphObj_at_linViolation {d : ℕ} {ιE ιI : Type*}
    [Fintype ιE] [Fintype ιI]
    (dF0 : EuclideanSpace ℝ (Fin d))
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    qpReducedObj dF0 g1 dg1 g2 dg2 H c w =
      qpEpigraphObj dF0 H c w (linConstraintViolation g1 dg1 g2 dg2 w) :=
  rfl

/-- Exact equivalence between minimizing `qpReducedObj` over `D` and minimizing `qpEpigraphObj`
over `{ (w, β) | w ∈ D ∧ IsQPSubproblemFeasible g1 dg1 g2 dg2 w β }` when `0 < c`. -/
theorem isQPMin_iff_epigraphMin {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (dF0 : EuclideanSpace ℝ (Fin d))
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 < c) (D : Set (EuclideanSpace ℝ (Fin d)))
    (dBar : EuclideanSpace ℝ (Fin d)) :
    (∀ w ∈ D, qpReducedObj dF0 g1 dg1 g2 dg2 H c dBar ≤ qpReducedObj dF0 g1 dg1 g2 dg2 H c w) ↔
      ∀ w ∈ D, ∀ β : ℝ, IsQPSubproblemFeasible g1 dg1 g2 dg2 w β →
        qpEpigraphObj dF0 H c dBar (linConstraintViolation g1 dg1 g2 dg2 dBar) ≤
          qpEpigraphObj dF0 H c w β := by
  refine ⟨fun hmin w hw β hfeas ↦ ?_, fun hmin w hw ↦ ?_⟩
  · exact (hmin w hw).trans (qpReducedObj_le_qpEpigraphObj dF0 g1 dg1 g2 dg2 H (le_of_lt hc) hfeas)
  · have hfeas_w :
        IsQPSubproblemFeasible g1 dg1 g2 dg2 w (linConstraintViolation g1 dg1 g2 dg2 w) :=
      (isQPSubproblemFeasible_iff g1 dg1 g2 dg2 w _).mpr le_rfl
    exact hmin w hw _ hfeas_w

/-- Strong midpoint convexity of `qpReducedObj` with modulus `ν₁ > 0` when `0 ≤ c` and
`IsCoerciveSymmetricMetric H ν₁ ν₂`. -/
theorem qpReducedObj_strong_midpoint {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (dF0 : EuclideanSpace ℝ (Fin d))
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} {ν₁ ν₂ : ℝ}
    (hH : IsCoerciveSymmetricMetric H ν₁ ν₂) {c : ℝ} (hc : 0 ≤ c)
    (u v : EuclideanSpace ℝ (Fin d)) :
    qpReducedObj dF0 g1 dg1 g2 dg2 H c ((1 / 2 : ℝ) • (u + v)) +
        (ν₁ / 8) * ‖u - v‖ ^ 2 ≤
      (1 / 2 : ℝ) * qpReducedObj dF0 g1 dg1 g2 dg2 H c u +
        (1 / 2 : ℝ) * qpReducedObj dF0 g1 dg1 g2 dg2 H c v := by
  have hlin : inner ℝ dF0 ((1 / 2 : ℝ) • (u + v)) =
      (1 / 2 : ℝ) * inner ℝ dF0 u + (1 / 2 : ℝ) * inner ℝ dF0 v := by
    simp only [inner_add_right, inner_smul_right]
    ring
  have hpen : c * linConstraintViolation g1 dg1 g2 dg2 ((1 / 2 : ℝ) • (u + v)) ≤
      (1 / 2 : ℝ) * (c * linConstraintViolation g1 dg1 g2 dg2 u) +
        (1 / 2 : ℝ) * (c * linConstraintViolation g1 dg1 g2 dg2 v) := by
    have hconv := linConstraintViolation_convex g1 dg1 g2 dg2 u v
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← smul_add] at hconv
    calc
      c * linConstraintViolation g1 dg1 g2 dg2 ((1 / 2 : ℝ) • (u + v))
          ≤ c * ((1 / 2 : ℝ) * linConstraintViolation g1 dg1 g2 dg2 u +
              (1 / 2 : ℝ) * linConstraintViolation g1 dg1 g2 dg2 v) :=
            mul_le_mul_of_nonneg_left hconv hc
      _ = (1 / 2 : ℝ) * (c * linConstraintViolation g1 dg1 g2 dg2 u) +
            (1 / 2 : ℝ) * (c * linConstraintViolation g1 dg1 g2 dg2 v) := by ring
  have hquad := hH.quad_strong_midpoint u v
  unfold qpReducedObj
  linarith

/-- Global lower bound on `qpReducedObj`: `-(‖dF0‖² / (2 ν₁)) ≤ qpReducedObj ... w` for all `w`. -/
theorem qpReducedObj_bddBelow {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (dF0 : EuclideanSpace ℝ (Fin d))
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} {ν₁ ν₂ : ℝ}
    (hH : IsCoerciveSymmetricMetric H ν₁ ν₂) {c : ℝ} (hc : 0 ≤ c)
    (D : Set (EuclideanSpace ℝ (Fin d))) :
    BddBelow (qpReducedObj dF0 g1 dg1 g2 dg2 H c '' D) := by
  refine ⟨-(‖dF0‖ ^ 2 / (2 * ν₁)), ?_⟩
  rintro _ ⟨w, _, rfl⟩
  rcases hH with ⟨hν₁, _, _, hbound⟩
  have h1 : -(‖dF0‖ * ‖w‖) ≤ inner ℝ dF0 w :=
    (abs_le.mp (abs_real_inner_le_norm dF0 w)).1
  have h2 : 0 ≤ c * linConstraintViolation g1 dg1 g2 dg2 w :=
    mul_nonneg hc (linConstraintViolation_nonneg g1 dg1 g2 dg2 w)
  have h3 : (1 / 2 : ℝ) * (ν₁ * ‖w‖ ^ 2) ≤ (1 / 2 : ℝ) * inner ℝ w (H w) :=
    mul_le_mul_of_nonneg_left (hbound w).1 (by norm_num)
  have hsq : 0 ≤ (ν₁ * ‖w‖ - ‖dF0‖) ^ 2 / (2 * ν₁) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hcomp : -(‖dF0‖ ^ 2 / (2 * ν₁)) ≤ -(‖dF0‖ * ‖w‖) + (1 / 2 : ℝ) * (ν₁ * ‖w‖ ^ 2) := by
    have hid : -(‖dF0‖ * ‖w‖) + (1 / 2 : ℝ) * (ν₁ * ‖w‖ ^ 2) - -(‖dF0‖ ^ 2 / (2 * ν₁)) =
        (ν₁ * ‖w‖ - ‖dF0‖) ^ 2 / (2 * ν₁) := by
      field_simp [ne_of_gt hν₁]
      ring
    linarith
  unfold qpReducedObj
  linarith

/-- Continuity of `qpReducedObj` on `EuclideanSpace ℝ (Fin d)`. -/
theorem qpReducedObj_continuous {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (dF0 : EuclideanSpace ℝ (Fin d))
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (c : ℝ) :
    Continuous (qpReducedObj dF0 g1 dg1 g2 dg2 H c) := by
  unfold qpReducedObj linConstraintViolation
  have hlin0 : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ inner ℝ dF0 w) :=
    continuous_const.inner continuous_id
  have hpen : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
      constraintViolation (fun i ↦ g1 i + inner ℝ (dg1 i) w)
        (fun j ↦ g2 j + inner ℝ (dg2 j) w)) :=
    continuous_constraintViolation
      (fun i ↦ continuous_const.add (continuous_const.inner continuous_id))
      (fun j ↦ continuous_const.add (continuous_const.inner continuous_id))
  have hHcont : Continuous H := LinearMap.continuous_of_finiteDimensional H
  have hquad : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ inner ℝ w (H w)) :=
    continuous_id.inner hHcont
  exact (hlin0.add (continuous_const.mul hpen)).add (continuous_const.mul hquad)

/-- Existence and uniqueness of the minimizer `d̄` of the reduced QP objective `qpReducedObj`
over any nonempty closed convex subset `D ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem existsUnique_qpReducedObj_minimizer {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (dF0 : EuclideanSpace ℝ (Fin d))
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} {ν₁ ν₂ : ℝ}
    (hH : IsCoerciveSymmetricMetric H ν₁ ν₂) {c : ℝ} (hc : 0 ≤ c)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_ne : D.Nonempty) (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) :
    ∃! dBar ∈ D, ∀ w ∈ D,
      qpReducedObj dF0 g1 dg1 g2 dg2 H c dBar ≤ qpReducedObj dF0 g1 dg1 g2 dg2 H c w := by
  set φ := qpReducedObj dF0 g1 dg1 g2 dg2 H c
  have hν₁ : 0 < ν₁ := hH.1
  have hbdd : BddBelow (φ '' D) := qpReducedObj_bddBelow dF0 g1 dg1 g2 dg2 hH hc D
  have himg_ne : (φ '' D).Nonempty := hD_ne.image φ
  set μ := sInf (φ '' D)
  have hex_seq : ∀ n : ℕ, ∃ x ∈ D, φ x < μ + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : μ < μ + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rcases (csInf_lt_iff hbdd himg_ne).mp hlt with ⟨y, ⟨x, hxD, rfl⟩, hy⟩
    exact ⟨x, hxD, hy⟩
  choose x hxD hxφ using hex_seq
  have hμ_le : ∀ w ∈ D, μ ≤ φ w := fun w hw ↦ csInf_le hbdd ⟨w, hw, rfl⟩
  have hpair_bound : ∀ m n : ℕ,
      (ν₁ / 8) * ‖x m - x n‖ ^ 2 ≤
        (1 / 2 : ℝ) * (1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)) := by
    intro m n
    have hmid_mem : (1 / 2 : ℝ) • (x m + x n) ∈ D := by
      rw [smul_add]
      exact hD_conv (hxD m) (hxD n) (by norm_num) (by norm_num) (by norm_num)
    have hmid_ge : μ ≤ φ ((1 / 2 : ℝ) • (x m + x n)) := hμ_le _ hmid_mem
    have hstrong := qpReducedObj_strong_midpoint dF0 g1 dg1 g2 dg2 hH hc (x m) (x n)
    have hm := le_of_lt (hxφ m)
    have hn := le_of_lt (hxφ n)
    linarith
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hpos_const : 0 < (ν₁ / 8) * ε ^ 2 := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ((ν₁ / 8) * ε ^ 2))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm1 : (N : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hm
    have hn1 : (N : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hn
    have h1 := (div_lt_iff₀ hpos_const).mp hN
    have hinv_m : 1 / ((m : ℝ) + 1) < (ν₁ / 8) * ε ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hinv_n : 1 / ((n : ℝ) + 1) < (ν₁ / 8) * ε ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hsq_lt : (ν₁ / 8) * ‖x m - x n‖ ^ 2 < (ν₁ / 8) * ε ^ 2 :=
      (hpair_bound m n).trans_lt (by linarith)
    have hsq_lt' : ‖x m - x n‖ ^ 2 < ε ^ 2 :=
      lt_of_mul_lt_mul_left hsq_lt (by positivity)
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (x m - x n)]
  obtain ⟨dBar, hdBar_tendsto⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hdBar_mem : dBar ∈ D :=
    hD_closed.mem_of_tendsto hdBar_tendsto (Eventually.of_forall hxD)
  have hφ_tendsto : Tendsto (fun n ↦ φ (x n)) atTop (𝓝 (φ dBar)) :=
    (qpReducedObj_continuous dF0 g1 dg1 g2 dg2 H c).continuousAt.tendsto.comp hdBar_tendsto
  have hupper_tendsto : Tendsto (fun n : ℕ ↦ μ + 1 / ((n : ℝ) + 1)) atTop (𝓝 μ) := by
    have hadd := (tendsto_const_nhds (x := μ)).add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero, one_div] using hadd
  have hφ_eq_μ : φ dBar = μ :=
    tendsto_nhds_unique hφ_tendsto
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tendsto
        (fun n ↦ hμ_le (x n) (hxD n)) (fun n ↦ le_of_lt (hxφ n)))
  refine ⟨dBar, ⟨hdBar_mem, fun w hw ↦ hφ_eq_μ.symm ▸ hμ_le w hw⟩, ?_⟩
  rintro d' ⟨hd'_mem, hd'_min⟩
  have hmid_mem : (1 / 2 : ℝ) • (d' + dBar) ∈ D := by
    rw [smul_add]
    exact hD_conv hd'_mem hdBar_mem (by norm_num) (by norm_num) (by norm_num)
  have h1 : φ d' ≤ φ ((1 / 2 : ℝ) • (d' + dBar)) := hd'_min _ hmid_mem
  have h2 : φ dBar ≤ φ ((1 / 2 : ℝ) • (d' + dBar)) := hφ_eq_μ.symm ▸ hμ_le _ hmid_mem
  have hstrong := qpReducedObj_strong_midpoint dF0 g1 dg1 g2 dg2 hH hc d' dBar
  have hsq : (ν₁ / 8) * ‖d' - dBar‖ ^ 2 ≤ 0 := by linarith
  have hsq' : ‖d' - dBar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq (by positivity)
  have hnorm : ‖d' - dBar‖ = 0 := by nlinarith [norm_nonneg (d' - dBar)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Existence and uniqueness of the epigraph solution `(d̄, β̄)` to the direction-finding
subproblem $\mathbf{P}_c(u)$ when `0 < c` and `D` is nonempty, closed, and convex. -/
theorem existsUnique_qpEpigraphObj_minimizer {d : ℕ} {ιE ιI : Type*} [Finite ιE] [Finite ιI]
    (dF0 : EuclideanSpace ℝ (Fin d))
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} {ν₁ ν₂ : ℝ}
    (hH : IsCoerciveSymmetricMetric H ν₁ ν₂) {c : ℝ} (hc : 0 < c)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_ne : D.Nonempty) (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) :
    ∃! p : EuclideanSpace ℝ (Fin d) × ℝ,
      (p.1 ∈ D ∧ IsQPSubproblemFeasible g1 dg1 g2 dg2 p.1 p.2) ∧
        ∀ w ∈ D, ∀ β : ℝ, IsQPSubproblemFeasible g1 dg1 g2 dg2 w β →
          qpEpigraphObj dF0 H c p.1 p.2 ≤ qpEpigraphObj dF0 H c w β := by
  have : Fintype ιE := Fintype.ofFinite ιE
  have : Fintype ιI := Fintype.ofFinite ιI
  obtain ⟨dBar, ⟨hdBar_mem, hdBar_min⟩, hdBar_uniq⟩ :=
    existsUnique_qpReducedObj_minimizer dF0 g1 dg1 g2 dg2 hH (le_of_lt hc)
      hD_ne hD_closed hD_conv
  set βBar := linConstraintViolation g1 dg1 g2 dg2 dBar
  have hfeasBar : IsQPSubproblemFeasible g1 dg1 g2 dg2 dBar βBar :=
    (isQPSubproblemFeasible_iff g1 dg1 g2 dg2 dBar βBar).mpr le_rfl
  refine ⟨(dBar, βBar), ⟨⟨hdBar_mem, hfeasBar⟩, ?_⟩, ?_⟩
  · exact (isQPMin_iff_epigraphMin dF0 g1 dg1 g2 dg2 H hc D dBar).mp hdBar_min
  · rintro ⟨w', β'⟩ ⟨⟨hw'_mem, hfeas'⟩, hmin'⟩
    have hw'_min : ∀ w ∈ D,
        qpReducedObj dF0 g1 dg1 g2 dg2 H c w' ≤ qpReducedObj dF0 g1 dg1 g2 dg2 H c w := by
      intro w hw
      have hfeas_w : IsQPSubproblemFeasible g1 dg1 g2 dg2 w
          (linConstraintViolation g1 dg1 g2 dg2 w) :=
        (isQPSubproblemFeasible_iff g1 dg1 g2 dg2 w _).mpr le_rfl
      exact (qpReducedObj_le_qpEpigraphObj dF0 g1 dg1 g2 dg2 H (le_of_lt hc) hfeas').trans
        (hmin' w hw _ hfeas_w)
    have hw'_eq : w' = dBar := hdBar_uniq w' ⟨hw'_mem, hw'_min⟩
    subst hw'_eq
    have hβ'_ge : βBar ≤ β' := (isQPSubproblemFeasible_iff g1 dg1 g2 dg2 w' β').mp hfeas'
    have hβ'_le : c * β' ≤ c * βBar := by
      have hle := hmin' w' hw'_mem βBar hfeasBar
      unfold qpEpigraphObj at hle
      linarith
    have hβ'_eq : β' = βBar := le_antisymm (le_of_mul_le_mul_left hβ'_le hc) hβ'_ge
    rw [hβ'_eq]

/-! ### Descent Function $\sigma_c^H(u)$ and Penalty Test Function $t_c(u)$ -/

/-- The descent function
$$\sigma_c^H(u) = \langle \nabla \bar{F}_0(u), \bar{d} \rangle + c (\bar{\beta} - M(u)).$$ -/
@[expose]
def descentFunction {d : ℕ} (dF0 : EuclideanSpace ℝ (Fin d)) (M0 c : ℝ)
    (dBar : EuclideanSpace ℝ (Fin d)) (βBar : ℝ) : ℝ :=
  inner ℝ dF0 dBar + c * (βBar - M0)

/-- The penalty test function
$$t_c(u) = \sigma_c^H(u) + \frac{M(u)}{c}.$$ -/
@[expose]
def penaltyTestFunction {d : ℕ} (dF0 : EuclideanSpace ℝ (Fin d)) (M0 c : ℝ)
    (dBar : EuclideanSpace ℝ (Fin d)) (βBar : ℝ) : ℝ :=
  descentFunction dF0 M0 c dBar βBar + M0 / c

/-- When `0 ∈ D` and `dBar` minimizes `qpReducedObj` on `D`, the descent function satisfies
`σ_c^H(u) ≤ -(1/2) ⟪d̄, H d̄⟫`. -/
theorem descentFunction_le_neg_half_quad {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (dF0 : EuclideanSpace ℝ (Fin d))
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (c : ℝ) {D : Set (EuclideanSpace ℝ (Fin d))} (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ D)
    {dBar : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ w ∈ D,
      qpReducedObj dF0 g1 dg1 g2 dg2 H c dBar ≤ qpReducedObj dF0 g1 dg1 g2 dg2 H c w) :
    descentFunction dF0 (constraintViolation g1 g2) c dBar
        (linConstraintViolation g1 dg1 g2 dg2 dBar) ≤
      -(1 / 2 : ℝ) * inner ℝ dBar (H dBar) := by
  have hle : qpReducedObj dF0 g1 dg1 g2 dg2 H c dBar ≤ qpReducedObj dF0 g1 dg1 g2 dg2 H c 0 :=
    hmin 0 h0
  rw [qpReducedObj_zero] at hle
  unfold qpReducedObj at hle
  unfold descentFunction
  linarith

/-- Under `IsCoerciveSymmetricMetric H ν₁ ν₂`, `σ_c^H(u) ≤ -(ν₁ / 2) ‖d̄‖²`. -/
theorem descentFunction_le_neg_half_norm_sq {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (dF0 : EuclideanSpace ℝ (Fin d))
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} {ν₁ ν₂ : ℝ}
    (hH : IsCoerciveSymmetricMetric H ν₁ ν₂)
    (c : ℝ) {D : Set (EuclideanSpace ℝ (Fin d))} (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ D)
    {dBar : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ w ∈ D,
      qpReducedObj dF0 g1 dg1 g2 dg2 H c dBar ≤ qpReducedObj dF0 g1 dg1 g2 dg2 H c w) :
    descentFunction dF0 (constraintViolation g1 g2) c dBar
        (linConstraintViolation g1 dg1 g2 dg2 dBar) ≤
      -(ν₁ / 2) * ‖dBar‖ ^ 2 := by
  have hq := descentFunction_le_neg_half_quad dF0 g1 dg1 g2 dg2 H c h0 hmin
  rcases hH with ⟨_, _, _, hbound⟩
  have hb := (hbound dBar).1
  linarith

/-- Nonpositivity of the descent function `σ_c^H(u) ≤ 0`. -/
theorem descentFunction_nonpos {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (dF0 : EuclideanSpace ℝ (Fin d))
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} {ν₁ ν₂ : ℝ}
    (hH : IsCoerciveSymmetricMetric H ν₁ ν₂)
    (c : ℝ) {D : Set (EuclideanSpace ℝ (Fin d))} (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ D)
    {dBar : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ w ∈ D,
      qpReducedObj dF0 g1 dg1 g2 dg2 H c dBar ≤ qpReducedObj dF0 g1 dg1 g2 dg2 H c w) :
    descentFunction dF0 (constraintViolation g1 g2) c dBar
      (linConstraintViolation g1 dg1 g2 dg2 dBar) ≤ 0 := by
  have hle := descentFunction_le_neg_half_norm_sq dF0 g1 dg1 g2 dg2 hH c h0 hmin
  have hν₁ : 0 < ν₁ := hH.1
  have hnonneg : 0 ≤ (ν₁ / 2) * ‖dBar‖ ^ 2 := by positivity
  linarith

/-- Stationarity criterion: `σ_c^H(u) = 0` if and only if `d̄ = 0`. -/
theorem descentFunction_eq_zero_iff_eq_zero {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (dF0 : EuclideanSpace ℝ (Fin d))
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} {ν₁ ν₂ : ℝ}
    (hH : IsCoerciveSymmetricMetric H ν₁ ν₂)
    (c : ℝ) {D : Set (EuclideanSpace ℝ (Fin d))} (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ D)
    {dBar : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ w ∈ D,
      qpReducedObj dF0 g1 dg1 g2 dg2 H c dBar ≤ qpReducedObj dF0 g1 dg1 g2 dg2 H c w) :
    descentFunction dF0 (constraintViolation g1 g2) c dBar
        (linConstraintViolation g1 dg1 g2 dg2 dBar) = 0 ↔
      dBar = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hd0 ↦ by simp [descentFunction, hd0]⟩
  have hle := descentFunction_le_neg_half_norm_sq dF0 g1 dg1 g2 dg2 hH c h0 hmin
  have hν₁ : 0 < ν₁ := hH.1
  have hsq : (ν₁ / 2) * ‖dBar‖ ^ 2 ≤ 0 := by linarith
  have hsq' : ‖dBar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq (by positivity)
  have hnorm : ‖dBar‖ = 0 := by nlinarith [norm_nonneg dBar]
  exact norm_eq_zero.mp hnorm

/-- Joint stationarity characterization: `σ_c^H(u) = 0` if and only if `d̄ = 0` and
`β̄ = constraintViolation g1 g2`. -/
theorem descentFunction_eq_zero_iff {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (dF0 : EuclideanSpace ℝ (Fin d))
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} {ν₁ ν₂ : ℝ}
    (hH : IsCoerciveSymmetricMetric H ν₁ ν₂)
    (c : ℝ) {D : Set (EuclideanSpace ℝ (Fin d))} (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ D)
    {dBar : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ w ∈ D,
      qpReducedObj dF0 g1 dg1 g2 dg2 H c dBar ≤ qpReducedObj dF0 g1 dg1 g2 dg2 H c w) :
    descentFunction dF0 (constraintViolation g1 g2) c dBar
        (linConstraintViolation g1 dg1 g2 dg2 dBar) = 0 ↔
      dBar = 0 ∧ linConstraintViolation g1 dg1 g2 dg2 dBar = constraintViolation g1 g2 := by
  rw [descentFunction_eq_zero_iff_eq_zero dF0 g1 dg1 g2 dg2 hH c h0 hmin]
  refine ⟨fun hd0 ↦ ⟨hd0, by simp [hd0]⟩, fun h ↦ h.1⟩

/-- Explicit penalty threshold ensuring `t_c(u) ≤ 0` when a linearized feasible direction
`d_feas ∈ D` exists. -/
theorem penaltyTestFunction_nonpos_of_large_penalty {d : ℕ} {ιE ιI : Type*}
    [Fintype ιE] [Fintype ιI]
    (dF0 : EuclideanSpace ℝ (Fin d))
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} {ν₁ ν₂ : ℝ}
    (hH : IsCoerciveSymmetricMetric H ν₁ ν₂)
    {D : Set (EuclideanSpace ℝ (Fin d))} (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ D)
    {dFeas : EuclideanSpace ℝ (Fin d)} (hdFeas : dFeas ∈ D)
    (hlinFeas : (∀ i, g1 i + inner ℝ (dg1 i) dFeas = 0) ∧
      (∀ j, g2 j + inner ℝ (dg2 j) dFeas ≤ 0))
    {c : ℝ}
    (hc_large : max 1 ((inner ℝ dF0 dFeas + (1 / 2 : ℝ) * inner ℝ dFeas (H dFeas) +
        constraintViolation g1 g2) / constraintViolation g1 g2) ≤ c)
    {dBar : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ w ∈ D,
      qpReducedObj dF0 g1 dg1 g2 dg2 H c dBar ≤ qpReducedObj dF0 g1 dg1 g2 dg2 H c w) :
    penaltyTestFunction dF0 (constraintViolation g1 g2) c dBar
      (linConstraintViolation g1 dg1 g2 dg2 dBar) ≤ 0 := by
  set M0 := constraintViolation g1 g2
  have hM0_nonneg : 0 ≤ M0 := constraintViolation_nonneg g1 g2
  rcases lt_or_eq_of_le hM0_nonneg with hM0_pos | hM0_zero
  · have hviol_zero : linConstraintViolation g1 dg1 g2 dg2 dFeas = 0 :=
      (constraintViolation_eq_zero_iff _ _).mpr hlinFeas
    have hle_feas : qpReducedObj dF0 g1 dg1 g2 dg2 H c dBar ≤
        inner ℝ dF0 dFeas + (1 / 2 : ℝ) * inner ℝ dFeas (H dFeas) := by
      have h := hmin dFeas hdFeas
      unfold qpReducedObj at h
      rw [hviol_zero, mul_zero, add_zero] at h
      exact h
    have hquad_nonneg : 0 ≤ (1 / 2 : ℝ) * inner ℝ dBar (H dBar) :=
      mul_nonneg (by norm_num) (hH.quad_nonneg dBar)
    set C0 := inner ℝ dF0 dFeas + (1 / 2 : ℝ) * inner ℝ dFeas (H dFeas)
    have hdesc_le : descentFunction dF0 M0 c dBar (linConstraintViolation g1 dg1 g2 dg2 dBar) ≤
        C0 - c * M0 := by
      unfold qpReducedObj at hle_feas
      unfold descentFunction
      linarith
    have hc1 : 1 ≤ c := (le_max_left _ _).trans hc_large
    have hc2 : (C0 + M0) / M0 ≤ c := (le_max_right _ _).trans hc_large
    have hdiv_le : M0 / c ≤ M0 := div_le_self hM0_nonneg hc1
    have hcm_ge : C0 + M0 ≤ c * M0 := (div_le_iff₀ hM0_pos).mp hc2
    unfold penaltyTestFunction
    linarith
  · have hdesc_nonpos := descentFunction_nonpos dF0 g1 dg1 g2 dg2 hH c h0 hmin
    unfold penaltyTestFunction
    dsimp [M0] at hM0_zero ⊢
    rw [← hM0_zero, zero_div, add_zero]
    rw [← hM0_zero] at hdesc_nonpos
    exact hdesc_nonpos

/-- Existence of a threshold `C₀` such that for all `c ≥ C₀` (`c > 0`), the QP subproblem solution
satisfies `t_c(u) ≤ 0`. -/
theorem exists_penalty_param_test_nonpos {d : ℕ} {ιE ιI : Type*}
    [Fintype ιE] [Fintype ιI]
    (dF0 : EuclideanSpace ℝ (Fin d))
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} {ν₁ ν₂ : ℝ}
    (hH : IsCoerciveSymmetricMetric H ν₁ ν₂)
    {D : Set (EuclideanSpace ℝ (Fin d))} (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ D)
    {dFeas : EuclideanSpace ℝ (Fin d)} (hdFeas : dFeas ∈ D)
    (hlinFeas : (∀ i, g1 i + inner ℝ (dg1 i) dFeas = 0) ∧
      (∀ j, g2 j + inner ℝ (dg2 j) dFeas ≤ 0)) :
    ∃ C₀ : ℝ, ∀ c : ℝ, 0 < c → C₀ ≤ c →
      ∀ dBar : EuclideanSpace ℝ (Fin d),
        (∀ w ∈ D, qpReducedObj dF0 g1 dg1 g2 dg2 H c dBar ≤
          qpReducedObj dF0 g1 dg1 g2 dg2 H c w) →
        penaltyTestFunction dF0 (constraintViolation g1 g2) c dBar
          (linConstraintViolation g1 dg1 g2 dg2 dBar) ≤ 0 := by
  refine ⟨max 1 ((inner ℝ dF0 dFeas + (1 / 2 : ℝ) * inner ℝ dFeas (H dFeas) +
    constraintViolation g1 g2) / constraintViolation g1 g2), ?_⟩
  intro c _hc hc_large dBar hmin
  exact penaltyTestFunction_nonpos_of_large_penalty dF0 g1 dg1 g2 dg2 hH h0 hdFeas hlinFeas
    hc_large hmin

/-- Finite termination of Step 2 of the exact penalty algorithm: for any `κ > 1` and `cPrev > 0`,
there exists `k : ℕ` such that `c = κ ^ k * cPrev` satisfies `t_c(u) ≤ 0`. -/
theorem exists_penalty_geometric_test_nonpos {d : ℕ} {ιE ιI : Type*}
    [Fintype ιE] [Fintype ιI]
    (dF0 : EuclideanSpace ℝ (Fin d))
    (g1 : ιE → ℝ) (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (g2 : ιI → ℝ) (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)} {ν₁ ν₂ : ℝ}
    (hH : IsCoerciveSymmetricMetric H ν₁ ν₂)
    {D : Set (EuclideanSpace ℝ (Fin d))} (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ D)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {dFeas : EuclideanSpace ℝ (Fin d)} (hdFeas : dFeas ∈ D)
    (hlinFeas : (∀ i, g1 i + inner ℝ (dg1 i) dFeas = 0) ∧
      (∀ j, g2 j + inner ℝ (dg2 j) dFeas ≤ 0))
    {κ cPrev : ℝ} (hκ : 1 < κ) (hcPrev : 0 < cPrev) :
    ∃ k : ℕ, ∃ dBar ∈ D,
      (∀ w ∈ D, qpReducedObj dF0 g1 dg1 g2 dg2 H (κ ^ k * cPrev) dBar ≤
        qpReducedObj dF0 g1 dg1 g2 dg2 H (κ ^ k * cPrev) w) ∧
      penaltyTestFunction dF0 (constraintViolation g1 g2) (κ ^ k * cPrev) dBar
        (linConstraintViolation g1 dg1 g2 dg2 dBar) ≤ 0 := by
  obtain ⟨C₀, hC₀⟩ := exists_penalty_param_test_nonpos dF0 g1 dg1 g2 dg2 hH h0 hdFeas hlinFeas
  have htendsto : Tendsto (fun k : ℕ ↦ κ ^ k * cPrev) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hκ).atTop_mul_const hcPrev
  obtain ⟨k, hk⟩ := (tendsto_atTop.mp htendsto C₀).exists
  have hc_pos : 0 < κ ^ k * cPrev := mul_pos (pow_pos (by linarith) k) hcPrev
  obtain ⟨dBar, ⟨hdBar_mem, hdBar_min⟩, _⟩ :=
    existsUnique_qpReducedObj_minimizer dF0 g1 dg1 g2 dg2 hH (le_of_lt hc_pos)
      ⟨0, h0⟩ hD_closed hD_conv
  exact ⟨k, dBar, hdBar_mem, hdBar_min, hC₀ _ hc_pos hk dBar hdBar_min⟩

/-! ### Finite Termination of the Armijo Line Search (Step 3) -/

/-- Finite termination of Step 3 of the exact penalty algorithm: when `F0`, `g1 i`, and `g2 j`
are Fréchet differentiable at `u` with gradients `dF0`, `dg1 i`, `dg2 j`, `0 < c`, `γ < 1`,
`0 < η < 1`, and `σ = σ_c^H(u) < 0`, there exists `m : ℕ` such that `α = η ^ m` satisfies the
Armijo sufficient decrease inequality
$$\bar{F}_c(u + \alpha \bar{d}) - \bar{F}_c(u) \le \gamma \alpha \sigma_c^H(u).$$ -/
theorem exists_armijo_step_le {d : ℕ} {ιE ιI : Type*} [Fintype ιE] [Fintype ιI]
    (F0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (g1 : EuclideanSpace ℝ (Fin d) → ιE → ℝ)
    (g2 : EuclideanSpace ℝ (Fin d) → ιI → ℝ)
    (u dBar dF0 : EuclideanSpace ℝ (Fin d))
    (dg1 : ιE → EuclideanSpace ℝ (Fin d))
    (dg2 : ιI → EuclideanSpace ℝ (Fin d))
    (hf0 : HasFDerivAt F0 (innerSL ℝ dF0) u)
    (hg1 : ∀ i, HasFDerivAt (fun x ↦ g1 x i) (innerSL ℝ (dg1 i)) u)
    (hg2 : ∀ j, HasFDerivAt (fun x ↦ g2 x j) (innerSL ℝ (dg2 j)) u)
    {c γ η : ℝ} (hc : 0 < c) (hγ : γ < 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hσ : descentFunction dF0 (constraintViolation (g1 u) (g2 u)) c dBar
      (linConstraintViolation (g1 u) dg1 (g2 u) dg2 dBar) < 0) :
    ∃ m : ℕ,
      exactPenalty F0 g1 g2 c (u + (η ^ m) • dBar) - exactPenalty F0 g1 g2 c u ≤
        γ * (η ^ m) * descentFunction dF0 (constraintViolation (g1 u) (g2 u)) c dBar
          (linConstraintViolation (g1 u) dg1 (g2 u) dg2 dBar) := by
  set M0 := constraintViolation (g1 u) (g2 u)
  set βBar := linConstraintViolation (g1 u) dg1 (g2 u) dg2 dBar
  set σ := descentFunction dF0 M0 c dBar βBar
  set L : ℝ := (1 + c * ((Fintype.card ιE : ℝ) + (Fintype.card ιI : ℝ))) * ‖dBar‖ + 1
  have hL_pos : 0 < L := by
    have h1 : 0 ≤ (1 + c * ((Fintype.card ιE : ℝ) + (Fintype.card ιI : ℝ))) * ‖dBar‖ := by
      positivity
    dsimp [L]
    linarith
  set ε : ℝ := (1 - γ) * (-σ) / L
  have hε_pos : 0 < ε := div_pos (mul_pos (by linarith) (by linarith)) hL_pos
  have hu_tendsto : Tendsto (fun α : ℝ ↦ u + α • dBar) (𝓝 0) (𝓝 u) := by
    have hcont : Continuous (fun α : ℝ ↦ u + α • dBar) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using hcont.tendsto (0 : ℝ)
  have hr0_ev : ∀ᶠ α : ℝ in 𝓝 0,
      |F0 (u + α • dBar) - F0 u - α * inner ℝ dF0 dBar| ≤ ε * |α| * ‖dBar‖ := by
    refine (hu_tendsto.eventually (hf0.isLittleO.bound hε_pos)).mono fun α hα ↦ ?_
    simp only [add_sub_cancel_left, innerSL_apply_apply, inner_smul_right, Real.norm_eq_abs,
      norm_smul] at hα
    calc
      |F0 (u + α • dBar) - F0 u - α * inner ℝ dF0 dBar| ≤ ε * (|α| * ‖dBar‖) := hα
      _ = ε * |α| * ‖dBar‖ := by ring
  have he1_ev : ∀ i : ιE, ∀ᶠ α : ℝ in 𝓝 0,
      |g1 (u + α • dBar) i - g1 u i - α * inner ℝ (dg1 i) dBar| ≤ ε * |α| * ‖dBar‖ := by
    intro i
    refine (hu_tendsto.eventually ((hg1 i).isLittleO.bound hε_pos)).mono fun α hα ↦ ?_
    simp only [add_sub_cancel_left, innerSL_apply_apply, inner_smul_right, Real.norm_eq_abs,
      norm_smul] at hα
    calc
      |g1 (u + α • dBar) i - g1 u i - α * inner ℝ (dg1 i) dBar| ≤ ε * (|α| * ‖dBar‖) := hα
      _ = ε * |α| * ‖dBar‖ := by ring
  have he2_ev : ∀ j : ιI, ∀ᶠ α : ℝ in 𝓝 0,
      |g2 (u + α • dBar) j - g2 u j - α * inner ℝ (dg2 j) dBar| ≤ ε * |α| * ‖dBar‖ := by
    intro j
    refine (hu_tendsto.eventually ((hg2 j).isLittleO.bound hε_pos)).mono fun α hα ↦ ?_
    simp only [add_sub_cancel_left, innerSL_apply_apply, inner_smul_right, Real.norm_eq_abs,
      norm_smul] at hα
    calc
      |g2 (u + α • dBar) j - g2 u j - α * inner ℝ (dg2 j) dBar| ≤ ε * (|α| * ‖dBar‖) := hα
      _ = ε * |α| * ‖dBar‖ := by ring
  have hall_ev : ∀ᶠ α : ℝ in 𝓝 0,
      |F0 (u + α • dBar) - F0 u - α * inner ℝ dF0 dBar| ≤ ε * |α| * ‖dBar‖ ∧
      (∀ i : ιE,
        |g1 (u + α • dBar) i - g1 u i - α * inner ℝ (dg1 i) dBar| ≤ ε * |α| * ‖dBar‖) ∧
      (∀ j : ιI,
        |g2 (u + α • dBar) j - g2 u j - α * inner ℝ (dg2 j) dBar| ≤ ε * |α| * ‖dBar‖) :=
    hr0_ev.and ((eventually_all.mpr he1_ev).and (eventually_all.mpr he2_ev))
  have hpow_tendsto : Tendsto (fun m : ℕ ↦ η ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hη0) hη1
  obtain ⟨m, hr0_m, he1_m, he2_m⟩ := (hpow_tendsto.eventually hall_ev).exists
  set α : ℝ := η ^ m
  have hα_pos : 0 < α := pow_pos hη0 m
  have hα_le_one : α ≤ 1 := pow_le_one₀ (le_of_lt hη0) (le_of_lt hη1)
  have hα_abs : |α| = α := abs_of_pos hα_pos
  set E_err : ℝ :=
    (∑ i : ιE, |g1 (u + α • dBar) i - g1 u i - α * inner ℝ (dg1 i) dBar|) +
    (∑ j : ιI, |g2 (u + α • dBar) j - g2 u j - α * inner ℝ (dg2 j) dBar|)
  have hE_nonneg : 0 ≤ E_err :=
    add_nonneg (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _))
      (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _))
  have hM0_nonneg : 0 ≤ M0 := constraintViolation_nonneg (g1 u) (g2 u)
  have hβBar_nonneg : 0 ≤ βBar := linConstraintViolation_nonneg (g1 u) dg1 (g2 u) dg2 dBar
  have hviol_le : constraintViolation (g1 (u + α • dBar)) (g2 (u + α • dBar)) ≤
      (1 - α) * M0 + α * βBar + E_err := by
    rw [constraintViolation_le_iff]
    refine ⟨by nlinarith, fun i ↦ ?_, fun j ↦ ?_⟩
    · set e1 := g1 (u + α • dBar) i - g1 u i - α * inner ℝ (dg1 i) dBar
      have hdecomp : g1 (u + α • dBar) i =
          (1 - α) * g1 u i + α * (g1 u i + inner ℝ (dg1 i) dBar) + e1 := by
        dsimp [e1]
        ring
      have hi0 : |g1 u i| ≤ M0 := abs_le_constraintViolation (g1 u) (g2 u) i
      have hi1 : |g1 u i + inner ℝ (dg1 i) dBar| ≤ βBar :=
        abs_le_constraintViolation (fun k ↦ g1 u k + inner ℝ (dg1 k) dBar)
          (fun k ↦ g2 u k + inner ℝ (dg2 k) dBar) i
      have he1_le : |e1| ≤ E_err :=
        le_add_of_le_of_nonneg
          (Finset.single_le_sum
            (f := fun k : ιE ↦ |g1 (u + α • dBar) k - g1 u k - α * inner ℝ (dg1 k) dBar|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
          (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _))
      calc
        |g1 (u + α • dBar) i|
            = |(1 - α) * g1 u i + α * (g1 u i + inner ℝ (dg1 i) dBar) + e1| := by rw [hdecomp]
        _ ≤ |(1 - α) * g1 u i + α * (g1 u i + inner ℝ (dg1 i) dBar)| + |e1| := abs_add_le _ _
        _ ≤ |(1 - α) * g1 u i| + |α * (g1 u i + inner ℝ (dg1 i) dBar)| + |e1| := by
          gcongr
          exact abs_add_le _ _
        _ = (1 - α) * |g1 u i| + α * |g1 u i + inner ℝ (dg1 i) dBar| + |e1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hα_pos]
        _ ≤ (1 - α) * M0 + α * βBar + E_err := by
          gcongr
    · set e2 := g2 (u + α • dBar) j - g2 u j - α * inner ℝ (dg2 j) dBar
      have hdecomp : g2 (u + α • dBar) j =
          (1 - α) * g2 u j + α * (g2 u j + inner ℝ (dg2 j) dBar) + e2 := by
        dsimp [e2]
        ring
      have hj0 : g2 u j ≤ M0 := le_constraintViolation (g1 u) (g2 u) j
      have hj1 : g2 u j + inner ℝ (dg2 j) dBar ≤ βBar :=
        le_constraintViolation (fun k ↦ g1 u k + inner ℝ (dg1 k) dBar)
          (fun k ↦ g2 u k + inner ℝ (dg2 k) dBar) j
      have he2_le : |e2| ≤ E_err :=
        le_add_of_nonneg_of_le
          (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _))
          (Finset.single_le_sum
            (f := fun k : ιI ↦ |g2 (u + α • dBar) k - g2 u k - α * inner ℝ (dg2 k) dBar|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
      have he2_le' : e2 ≤ E_err := (le_abs_self e2).trans he2_le
      rw [hdecomp]
      gcongr
  have hE_bound : E_err ≤ ((Fintype.card ιE : ℝ) + (Fintype.card ιI : ℝ)) * (ε * α * ‖dBar‖) := by
    have hs1 : (∑ i : ιE, |g1 (u + α • dBar) i - g1 u i - α * inner ℝ (dg1 i) dBar|) ≤
        (Fintype.card ιE : ℝ) * (ε * α * ‖dBar‖) := by
      calc
        (∑ i : ιE, |g1 (u + α • dBar) i - g1 u i - α * inner ℝ (dg1 i) dBar|)
            ≤ ∑ _i : ιE, ε * α * ‖dBar‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              simpa [hα_abs] using he1_m i
        _ = (Fintype.card ιE : ℝ) * (ε * α * ‖dBar‖) := by
          simp
    have hs2 : (∑ j : ιI, |g2 (u + α • dBar) j - g2 u j - α * inner ℝ (dg2 j) dBar|) ≤
        (Fintype.card ιI : ℝ) * (ε * α * ‖dBar‖) := by
      calc
        (∑ j : ιI, |g2 (u + α • dBar) j - g2 u j - α * inner ℝ (dg2 j) dBar|)
            ≤ ∑ _j : ιI, ε * α * ‖dBar‖ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              simpa [hα_abs] using he2_m j
        _ = (Fintype.card ιI : ℝ) * (ε * α * ‖dBar‖) := by
          simp
    dsimp [E_err]
    linarith
  have hr0_bound : F0 (u + α • dBar) - F0 u - α * inner ℝ dF0 dBar ≤ ε * α * ‖dBar‖ := by
    have h := (le_abs_self _).trans hr0_m
    simpa [hα_abs] using h
  have herr_total : ε * α * ‖dBar‖ + c * E_err ≤ (1 - γ) * (-σ) * α := by
    have hcE : c * E_err ≤
        c * (((Fintype.card ιE : ℝ) + (Fintype.card ιI : ℝ)) * (ε * α * ‖dBar‖)) :=
      mul_le_mul_of_nonneg_left hE_bound (le_of_lt hc)
    have hL_ge : (1 + c * ((Fintype.card ιE : ℝ) + (Fintype.card ιI : ℝ))) * ‖dBar‖ ≤ L := by
      dsimp [L]
      linarith
    have hεα_nonneg : 0 ≤ ε * α := mul_nonneg (le_of_lt hε_pos) (le_of_lt hα_pos)
    calc
      ε * α * ‖dBar‖ + c * E_err
          ≤ ε * α * ((1 + c * ((Fintype.card ιE : ℝ) + (Fintype.card ιI : ℝ))) * ‖dBar‖) := by
            linarith
      _ ≤ ε * α * L := mul_le_mul_of_nonneg_left hL_ge hεα_nonneg
      _ = (ε * L) * α := by ring
      _ = (1 - γ) * (-σ) * α := by
        dsimp [ε]
        rw [div_mul_cancel₀ _ (ne_of_gt hL_pos)]
  have hpen_diff : exactPenalty F0 g1 g2 c (u + α • dBar) - exactPenalty F0 g1 g2 c u ≤
      α * σ + (ε * α * ‖dBar‖ + c * E_err) := by
    simp only [exactPenalty_apply]
    have hc_viol : c * (constraintViolation (g1 (u + α • dBar)) (g2 (u + α • dBar)) - M0) ≤
        c * (α * (βBar - M0) + E_err) := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hc)
      dsimp [M0] at hviol_le ⊢
      linarith
    have hσ_eq : α * σ = α * inner ℝ dF0 dBar + c * (α * (βBar - M0)) := by
      dsimp [σ, descentFunction]
      ring
    dsimp [M0] at hc_viol ⊢
    linarith
  have hfinal : α * σ + (1 - γ) * (-σ) * α = γ * α * σ := by ring
  refine ⟨m, ?_⟩
  dsimp [α, σ, βBar, M0] at hpen_diff herr_total hfinal ⊢
  linarith

end Papers.arxiv_2101_05829
