module

/-
Source paper attribution (adapted work):
  Author: Zsolt Páles.
  Title: "A maximum theorem for generalized convex functions",
  arXiv:2112.10181 (arXiv:2112.10181v1, 2021-12-19), https://arxiv.org/abs/2112.10181v1.
  Copyright © 2021 Zsolt Páles; source licensed under Creative Commons Attribution 4.0
  International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
  Provided without warranties per Section 5 (Disclaimer of Warranties and Limitation of
  Liability) of CC BY 4.0.
  Adaptation notice: This Lean 4 formalization is an AI-generated mathematical adaptation
  of the source preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2112_10181.GeneralizedConvex

import Papers.arxiv_2112_10181.MaximumTheorem

/-!
# Generalized Convex Karush–Kuhn–Tucker Theorem

This module formalizes Section 4 (the Fritz John / Karush–Kuhn–Tucker optimality theorem for
generalized `(op, p, q)`-convex functions) of Zsolt Páles,
*"A maximum theorem for generalized convex functions"* (`arXiv:2112.10181v1`), in Lean with
standard axioms:

1. **Inequality-constrained minimization problem `(MP)`**: for an objective `f₀ : X → ℝ` and a
   constraint family `f : ι → X → ℝ`, `constrainedFeasibleSet f` is
   `{x : X | ∀ i, f i x ≤ 0}` and `IsConstrainedSolution f₀ f x₀` expresses primal
   admissibility `∀ i, f i x₀ ≤ 0` together with optimality
   `IsMinOn f₀ (constrainedFeasibleSet f) x₀`.
2. **Necessary KKT / Fritz John multipliers**: when `f₀` and `f₁, ..., fₙ` are `(op, p, q)`-convex
   (`0 < p`, `0 < q`), `f₀ x₀ = 0`, and `x₀` solves `(MP)`, Páles's Discrete Maximum Theorem yields
   simplex multipliers `w : Convexity.StdSimplex ℝ (Fin (n + 1))` satisfying complementary
   slackness `(TR)` `∀ i, w.weights i.succ * f i x₀ = 0` and global Lagrangian nonnegativity `(EL)`
   `∀ x, 0 ≤ w.weights 0 * f₀ x + ∑ i, w.weights i.succ * f i x`
   (`exists_stdSimplex_kkt_of_isConstrainedSolution`,
   `exists_stdSimplex_kkt_weights_of_isConstrainedSolution`,
   `exists_option_stdSimplex_kkt_of_isConstrainedSolution`). Under Slater strict feasibility
   (`∃ x_s, ∀ i, f i x_s < 0`), the objective multiplier satisfies `0 < w.weights 0`
   (`pos_weight_zero_of_slater`, `exists_pos_stdSimplex_kkt_of_slater`). When
   `p + q = 1`, shifting `f₀` by `f₀ x₀` eliminates the normalization `f₀ x₀ = 0`
   (`exists_stdSimplex_kkt_sub_of_add_eq_one`).
3. **Sufficient KKT conditions and sharpness counterexamples**: we formalize both the exact
   optimality conclusion established by the proof (`IsMinOn f₀ (constrainedFeasibleSet f) x₀`,
   `isMinOn_constrainedFeasibleSet_of_lagrangian_le`,
   `isMinOn_constrainedFeasibleSet_of_kkt_nonpos`,
   `isMinOn_constrainedFeasibleSet_of_kkt`), the full constrained-solution converse under
   primal admissibility `∀ i, f i x₀ ≤ 0` (`isConstrainedSolution_of_kkt_nonpos`,
   `isConstrainedSolution_of_kkt`, `isConstrainedSolution_of_option_kkt`), the
   necessary-and-sufficient KKT equivalence under Slater qualification
   (`isConstrainedSolution_iff_exists_pos_stdSimplex_kkt_of_slater`), and concrete intended-
   domain positive and negative witnesses on `ℝ`.

## Main declarations

- `Papers.«arxiv_2112_10181».constrainedFeasibleSet`,
  `Papers.«arxiv_2112_10181».constrainedFeasibleSet_def`,
  `Papers.«arxiv_2112_10181».mem_constrainedFeasibleSet_iff`,
  `Papers.«arxiv_2112_10181».constrainedFeasibleSet_empty`.
- `Papers.«arxiv_2112_10181».IsConstrainedSolution`,
  `Papers.«arxiv_2112_10181».isConstrainedSolution_def`,
  `Papers.«arxiv_2112_10181».isConstrainedSolution_iff`,
  `Papers.«arxiv_2112_10181».IsConstrainedSolution.feasible`,
  `Papers.«arxiv_2112_10181».IsConstrainedSolution.isMinOn`,
  `Papers.«arxiv_2112_10181».IsConstrainedSolution.le_of_feasible`.
- `Papers.«arxiv_2112_10181».exists_stdSimplex_kkt_of_isConstrainedSolution`,
  `Papers.«arxiv_2112_10181».exists_stdSimplex_kkt_weights_of_isConstrainedSolution`,
  `Papers.«arxiv_2112_10181».exists_option_stdSimplex_kkt_of_isConstrainedSolution`,
  `Papers.«arxiv_2112_10181».pos_weight_zero_of_slater`,
  `Papers.«arxiv_2112_10181».exists_pos_stdSimplex_kkt_of_slater`,
  `Papers.«arxiv_2112_10181».IsGenConvex.sub_const_of_add_eq_one`,
  `Papers.«arxiv_2112_10181».exists_stdSimplex_kkt_sub_of_add_eq_one`.
- `Papers.«arxiv_2112_10181».isMinOn_constrainedFeasibleSet_of_lagrangian_le`,
  `Papers.«arxiv_2112_10181».isMinOn_constrainedFeasibleSet_of_kkt_nonpos`,
  `Papers.«arxiv_2112_10181».isMinOn_constrainedFeasibleSet_of_kkt`,
  `Papers.«arxiv_2112_10181».isConstrainedSolution_of_kkt_nonpos`,
  `Papers.«arxiv_2112_10181».isConstrainedSolution_of_kkt`,
  `Papers.«arxiv_2112_10181».isConstrainedSolution_of_option_kkt`,
  `Papers.«arxiv_2112_10181».isConstrainedSolution_iff_exists_pos_stdSimplex_kkt_of_slater`.
- `Papers.«arxiv_2112_10181».kkt_infeasible_counterexample_real`,
  `Papers.«arxiv_2112_10181».not_forall_isConstrainedSolution_of_kkt_without_feasible`,
  `Papers.«arxiv_2112_10181».kkt_nonzero_objective_counterexample_real`,
  `Papers.«arxiv_2112_10181».kkt_active_constraint_witness_real`.

## Source correspondence

- `arXiv:2112.10181v1`, Section 4 (lines 347–395):
  - Constrained problem `(MP)` (lines 353–355, 379):
    `Papers.«arxiv_2112_10181».constrainedFeasibleSet`,
    `Papers.«arxiv_2112_10181».IsConstrainedSolution`.
  - Theorem 12 (`\Thm{*}` in `main.tex`), forward necessity of `(TR)` and `(EL)`
    (lines 352–363, 368–385):
    `Papers.«arxiv_2112_10181».exists_stdSimplex_kkt_of_isConstrainedSolution`,
    `Papers.«arxiv_2112_10181».exists_stdSimplex_kkt_weights_of_isConstrainedSolution`,
    `Papers.«arxiv_2112_10181».exists_option_stdSimplex_kkt_of_isConstrainedSolution`.
  - Theorem 12 (`\Thm{*}` in `main.tex`), converse sufficiency (lines 364–365, 386–395):
    `Papers.«arxiv_2112_10181».isMinOn_constrainedFeasibleSet_of_kkt`,
    `Papers.«arxiv_2112_10181».isConstrainedSolution_of_kkt`,
    `Papers.«arxiv_2112_10181».kkt_infeasible_counterexample_real`,
    `Papers.«arxiv_2112_10181».not_forall_isConstrainedSolution_of_kkt_without_feasible`,
    `Papers.«arxiv_2112_10181».kkt_nonzero_objective_counterexample_real`.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.«arxiv_2112_10181»

/-! ### Constrained optimization problem `(MP)`: admissible set and solutions -/

section ConstrainedProblem

/-- The admissible (feasible) set `{x : X | ∀ i, f i x ≤ 0}` of the inequality-constrained
optimization problem `minimize f₀(x) subject to ∀ i, f i x ≤ 0`. -/
def constrainedFeasibleSet {X ι : Type*} (f : ι → X → ℝ) : Set X :=
  {x : X | ∀ i, f i x ≤ 0}

/-- Definitional equality for `constrainedFeasibleSet`. -/
theorem constrainedFeasibleSet_def {X ι : Type*} (f : ι → X → ℝ) :
    constrainedFeasibleSet f = {x : X | ∀ i, f i x ≤ 0} := by
  rfl

@[simp, grind =]
theorem mem_constrainedFeasibleSet_iff {X ι : Type*} {f : ι → X → ℝ} {x : X} :
    x ∈ constrainedFeasibleSet f ↔ ∀ i, f i x ≤ 0 :=
  Iff.rfl

/-- When the constraint index type `ι` is empty, every point of `X` is admissible. -/
theorem constrainedFeasibleSet_empty {X ι : Type*} [IsEmpty ι] (f : ι → X → ℝ) :
    constrainedFeasibleSet f = Set.univ := by
  ext x
  simp

/-- A point `x₀ : X` is a solution of the constrained minimization problem
`minimize f₀(x) subject to ∀ i, f i x ≤ 0` if `x₀` belongs to `constrainedFeasibleSet f` and
minimizes `f₀` over `constrainedFeasibleSet f`. -/
def IsConstrainedSolution {X ι : Type*} (f₀ : X → ℝ) (f : ι → X → ℝ) (x₀ : X) : Prop :=
  x₀ ∈ constrainedFeasibleSet f ∧ IsMinOn f₀ (constrainedFeasibleSet f) x₀

/-- Definitional characterization of `IsConstrainedSolution`. -/
theorem isConstrainedSolution_def {X ι : Type*} (f₀ : X → ℝ) (f : ι → X → ℝ) (x₀ : X) :
    IsConstrainedSolution f₀ f x₀ ↔
      x₀ ∈ constrainedFeasibleSet f ∧ IsMinOn f₀ (constrainedFeasibleSet f) x₀ :=
  Iff.rfl

@[simp, grind =]
theorem isConstrainedSolution_iff {X ι : Type*} {f₀ : X → ℝ} {f : ι → X → ℝ} {x₀ : X} :
    IsConstrainedSolution f₀ f x₀ ↔
      (∀ i, f i x₀ ≤ 0) ∧ ∀ x : X, (∀ i, f i x ≤ 0) → f₀ x₀ ≤ f₀ x := by
  rw [isConstrainedSolution_def, mem_constrainedFeasibleSet_iff, isMinOn_iff]
  simp only [mem_constrainedFeasibleSet_iff]

/-- Every constrained solution belongs to `constrainedFeasibleSet f`. -/
theorem IsConstrainedSolution.feasible {X ι : Type*} {f₀ : X → ℝ} {f : ι → X → ℝ} {x₀ : X}
    (h : IsConstrainedSolution f₀ f x₀) : x₀ ∈ constrainedFeasibleSet f :=
  h.1

/-- Every constrained solution minimizes `f₀` on `constrainedFeasibleSet f`. -/
theorem IsConstrainedSolution.isMinOn {X ι : Type*} {f₀ : X → ℝ} {f : ι → X → ℝ} {x₀ : X}
    (h : IsConstrainedSolution f₀ f x₀) : IsMinOn f₀ (constrainedFeasibleSet f) x₀ :=
  h.2

/-- At any feasible point `x`, `f₀ x₀ ≤ f₀ x` for a constrained solution `x₀`. -/
theorem IsConstrainedSolution.le_of_feasible {X ι : Type*} {f₀ : X → ℝ} {f : ι → X → ℝ}
    {x₀ x : X} (h : IsConstrainedSolution f₀ f x₀) (hx : ∀ i, f i x ≤ 0) :
    f₀ x₀ ≤ f₀ x :=
  (isConstrainedSolution_iff.1 h).2 x hx

end ConstrainedProblem

/-! ### Necessary Fritz John / Karush–Kuhn–Tucker multipliers -/

section Necessity

private lemma term_eq_zero_of_sum_nonneg {ι : Type*} [Fintype ι] {g : ι → ℝ}
    (hnonpos : ∀ i, g i ≤ 0) (hsum : 0 ≤ ∑ i, g i) (i : ι) : g i = 0 := by
  classical
  have herase_nonpos : ∑ j ∈ Finset.univ.erase i, g j ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ hnonpos j
  have hsplit : g i + ∑ j ∈ Finset.univ.erase i, g j = ∑ j, g j :=
    Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)
  linarith [hnonpos i]

/-- **Necessary KKT / Fritz John conditions for `(op, p, q)`-convex optimization (`Fin n`).**
Let `op : X → X → X` be a binary operation, `0 < p`, `0 < q`, and `f₀ : X → ℝ`,
`f : Fin n → X → ℝ` be `(op, p, q)`-convex functions. If `f₀ x₀ = 0` and `x₀` is a constrained
solution of `minimize f₀(x) subject to ∀ i, f i x ≤ 0`, then there exists
`w : Convexity.StdSimplex ℝ (Fin (n + 1))` such that `w.weights i.succ * f i x₀ = 0` for all
`i : Fin n` and `0 ≤ w.weights 0 * f₀ x + ∑ i : Fin n, w.weights i.succ * f i x` for all `x : X`. -/
theorem exists_stdSimplex_kkt_of_isConstrainedSolution {X : Type*} {op : X → X → X} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {n : ℕ} {f₀ : X → ℝ} {f : Fin n → X → ℝ}
    (hf₀ : IsGenConvex op p q f₀) (hf : ∀ i, IsGenConvex op p q (f i))
    {x₀ : X} (hx₀_zero : f₀ x₀ = 0) (hsol : IsConstrainedSolution f₀ f x₀) :
    ∃ w : Convexity.StdSimplex ℝ (Fin (n + 1)),
      (∀ i : Fin n, w.weights i.succ * f i x₀ = 0) ∧
      ∀ x : X, 0 ≤ w.weights 0 * f₀ x + ∑ i : Fin n, w.weights i.succ * f i x := by
  let F : Fin (n + 1) → X → ℝ := Fin.cons f₀ f
  have hF_conv : ∀ j : Fin (n + 1), IsGenConvex op p q (F j) :=
    Fin.forall_fin_succ.2 ⟨hf₀, hf⟩
  have hF_max : ∀ x : X, 0 ≤ TauCeti.finsetSupFun Finset.univ
      (Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.le_add_left 1 n⟩⟩) F x := by
    intro x
    by_cases hfeas : ∀ i : Fin n, f i x ≤ 0
    · have h0 : 0 ≤ F 0 x := by
        simp only [F, Fin.cons_zero]
        linarith [hsol.le_of_feasible hfeas]
      exact h0.trans (TauCeti.le_finsetSupFun _ F (Finset.mem_univ 0) x)
    · push Not at hfeas
      obtain ⟨i, hi_pos⟩ := hfeas
      have hi : 0 ≤ F i.succ x := by
        simp only [F, Fin.cons_succ]
        exact hi_pos.le
      exact hi.trans (TauCeti.le_finsetSupFun _ F (Finset.mem_univ i.succ) x)
  obtain ⟨w, hw⟩ := pales_genConvex_max hp hq (Nat.le_add_left 1 n) hF_conv hF_max
  have hel : ∀ x : X, 0 ≤ w.weights 0 * f₀ x + ∑ i : Fin n, w.weights i.succ * f i x := by
    intro x
    have hwx := hw x
    rw [Fin.sum_univ_succ] at hwx
    simpa only [F, Fin.cons_zero, Fin.cons_succ] using hwx
  have htr : ∀ i : Fin n, w.weights i.succ * f i x₀ = 0 := by
    have hnonpos : ∀ j : Fin n, w.weights j.succ * f j x₀ ≤ 0 := fun j ↦
      mul_nonpos_of_nonneg_of_nonpos (w.weights_nonneg j.succ)
        ((mem_constrainedFeasibleSet_iff.1 hsol.feasible) j)
    have hsum_nonneg : 0 ≤ ∑ j : Fin n, w.weights j.succ * f j x₀ := by
      have hx₀ := hel x₀
      rw [hx₀_zero, mul_zero, zero_add] at hx₀
      exact hx₀
    exact term_eq_zero_of_sum_nonneg hnonpos hsum_nonneg
  exact ⟨w, htr, hel⟩

/-- **Necessary KKT / Fritz John conditions (coordinate multiplier form).**
Under the hypotheses of `Papers.«arxiv_2112_10181».exists_stdSimplex_kkt_of_isConstrainedSolution`,
there exist
nonnegative multipliers `lam₀ : ℝ` and `lam : Fin n → ℝ` with `lam₀ + ∑ i, lam i = 1`,
`∀ i, lam i * f i x₀ = 0`, and `∀ x : X, 0 ≤ lam₀ * f₀ x + ∑ i, lam i * f i x`. -/
theorem exists_stdSimplex_kkt_weights_of_isConstrainedSolution {X : Type*} {op : X → X → X}
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {n : ℕ} {f₀ : X → ℝ} {f : Fin n → X → ℝ}
    (hf₀ : IsGenConvex op p q f₀) (hf : ∀ i, IsGenConvex op p q (f i))
    {x₀ : X} (hx₀_zero : f₀ x₀ = 0) (hsol : IsConstrainedSolution f₀ f x₀) :
    ∃ (lam₀ : ℝ) (lam : Fin n → ℝ),
      0 ≤ lam₀ ∧
      (∀ i, 0 ≤ lam i) ∧
      lam₀ + ∑ i, lam i = 1 ∧
      (∀ i, lam i * f i x₀ = 0) ∧
      ∀ x : X, 0 ≤ lam₀ * f₀ x + ∑ i, lam i * f i x := by
  obtain ⟨w, htr, hel⟩ :=
    exists_stdSimplex_kkt_of_isConstrainedSolution hp hq hf₀ hf hx₀_zero hsol
  have htot := w.total_of_fintype
  rw [Fin.sum_univ_succ] at htot
  exact ⟨w.weights 0, fun i ↦ w.weights i.succ, w.weights_nonneg 0,
    fun i ↦ w.weights_nonneg i.succ, htot, htr, hel⟩

/-- **Necessary KKT / Fritz John conditions over a finite constraint index `[Fintype ι]`.**
Bundling the objective multiplier at `none : Option ι` and constraint multipliers at `some i`, a
constrained solution `x₀` with `f₀ x₀ = 0` admits `w : Convexity.StdSimplex ℝ (Option ι)` satisfying
complementary slackness and Lagrangian nonnegativity. -/
theorem exists_option_stdSimplex_kkt_of_isConstrainedSolution {X ι : Type*} [Fintype ι]
    {op : X → X → X} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {f₀ : X → ℝ} {f : ι → X → ℝ}
    (hf₀ : IsGenConvex op p q f₀) (hf : ∀ i, IsGenConvex op p q (f i))
    {x₀ : X} (hx₀_zero : f₀ x₀ = 0) (hsol : IsConstrainedSolution f₀ f x₀) :
    ∃ w : Convexity.StdSimplex ℝ (Option ι),
      (∀ i : ι, w.weights (some i) * f i x₀ = 0) ∧
      ∀ x : X, 0 ≤ w.weights none * f₀ x + ∑ i : ι, w.weights (some i) * f i x := by
  let F : Option ι → X → ℝ := fun o ↦ Option.elim o f₀ f
  have hF_conv : ∀ o : Option ι, IsGenConvex op p q (F o) := fun o ↦ by
    cases o with
    | none => exact hf₀
    | some i => exact hf i
  have hF_max : ∀ x : X, 0 ≤ TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty F x := by
    intro x
    by_cases hfeas : ∀ i : ι, f i x ≤ 0
    · have h0 : 0 ≤ F none x := by
        simp only [F, Option.elim_none]
        linarith [hsol.le_of_feasible hfeas]
      exact h0.trans (TauCeti.le_finsetSupFun Finset.univ_nonempty F (Finset.mem_univ none) x)
    · push Not at hfeas
      obtain ⟨i, hi_pos⟩ := hfeas
      have hi : 0 ≤ F (some i) x := by
        simp only [F, Option.elim_some]
        exact hi_pos.le
      exact hi.trans
        (TauCeti.le_finsetSupFun Finset.univ_nonempty F (Finset.mem_univ (some i)) x)
  obtain ⟨w, hw⟩ := exists_stdSimplex_nonneg_sum_of_isGenConvex hp hq hF_conv hF_max
  have hel : ∀ x : X, 0 ≤ w.weights none * f₀ x + ∑ i : ι, w.weights (some i) * f i x := by
    intro x
    have hwx := hw x
    rw [Fintype.sum_option] at hwx
    simpa only [F, Option.elim_none, Option.elim_some] using hwx
  have htr : ∀ i : ι, w.weights (some i) * f i x₀ = 0 := by
    have hnonpos : ∀ j : ι, w.weights (some j) * f j x₀ ≤ 0 := fun j ↦
      mul_nonpos_of_nonneg_of_nonpos (w.weights_nonneg (some j))
        ((mem_constrainedFeasibleSet_iff.1 hsol.feasible) j)
    have hsum_nonneg : 0 ≤ ∑ j : ι, w.weights (some j) * f j x₀ := by
      have hx₀ := hel x₀
      rw [hx₀_zero, mul_zero, zero_add] at hx₀
      exact hx₀
    exact term_eq_zero_of_sum_nonneg hnonpos hsum_nonneg
  exact ⟨w, htr, hel⟩

/-- **Slater constraint qualification forces a strictly positive objective multiplier.**
If `w : Convexity.StdSimplex ℝ (Fin (n + 1))` satisfies Lagrangian nonnegativity
`∀ x : X, 0 ≤ w.weights 0 * f₀ x + ∑ i : Fin n, w.weights i.succ * f i x` and there exists a
strictly feasible point `x_s : X` with `∀ i : Fin n, f i x_s < 0`, then `0 < w.weights 0`. -/
theorem pos_weight_zero_of_slater {X : Type*} {n : ℕ} {f₀ : X → ℝ} {f : Fin n → X → ℝ}
    {w : Convexity.StdSimplex ℝ (Fin (n + 1))}
    (hel : ∀ x : X, 0 ≤ w.weights 0 * f₀ x + ∑ i : Fin n, w.weights i.succ * f i x)
    {x_s : X} (hslater : ∀ i : Fin n, f i x_s < 0) :
    0 < w.weights 0 := by
  refine lt_of_le_of_ne (w.weights_nonneg 0) fun hw0_eq ↦ ?_
  have hw0 : w.weights 0 = 0 := hw0_eq.symm
  have htot := w.total_of_fintype
  rw [Fin.sum_univ_succ, hw0, zero_add] at htot
  have hex_pos : ∃ i : Fin n, 0 < w.weights i.succ := by
    by_contra! hall_nonpos
    have hsum_le : ∑ i : Fin n, w.weights i.succ ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hall_nonpos i
    linarith
  obtain ⟨i₀, hi₀_pos⟩ := hex_pos
  classical
  have hi₀_neg : w.weights i₀.succ * f i₀ x_s < 0 :=
    mul_neg_of_pos_of_neg hi₀_pos (hslater i₀)
  have herase_nonpos : ∑ j ∈ Finset.univ.erase i₀, w.weights j.succ * f j x_s ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (w.weights_nonneg j.succ) (hslater j).le
  have hsplit : w.weights i₀.succ * f i₀ x_s +
      ∑ j ∈ Finset.univ.erase i₀, w.weights j.succ * f j x_s =
      ∑ j : Fin n, w.weights j.succ * f j x_s :=
    Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ w.weights j.succ * f j x_s)
      (Finset.mem_univ i₀)
  have hel_xs := hel x_s
  rw [hw0, zero_mul, zero_add] at hel_xs
  linarith

/-- **Necessary KKT theorem under Slater strict feasibility (`0 < w.weights 0`).**
If `f₀` and `f i` are `(op, p, q)`-convex (`0 < p`, `0 < q`), `f₀ x₀ = 0`, `x₀` solves `(MP)`,
and there exists a strictly feasible point `x_s` (`∀ i, f i x_s < 0`), then there exists a simplex
multiplier `w : Convexity.StdSimplex ℝ (Fin (n + 1))` with `0 < w.weights 0` satisfying `(TR)` and
`(EL)`. -/
theorem exists_pos_stdSimplex_kkt_of_slater {X : Type*} {op : X → X → X} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {n : ℕ} {f₀ : X → ℝ} {f : Fin n → X → ℝ}
    (hf₀ : IsGenConvex op p q f₀) (hf : ∀ i, IsGenConvex op p q (f i))
    {x₀ : X} (hx₀_zero : f₀ x₀ = 0) (hsol : IsConstrainedSolution f₀ f x₀)
    (hslater : ∃ x_s : X, ∀ i : Fin n, f i x_s < 0) :
    ∃ w : Convexity.StdSimplex ℝ (Fin (n + 1)),
      0 < w.weights 0 ∧
      (∀ i : Fin n, w.weights i.succ * f i x₀ = 0) ∧
      ∀ x : X, 0 ≤ w.weights 0 * f₀ x + ∑ i : Fin n, w.weights i.succ * f i x := by
  obtain ⟨w, htr, hel⟩ :=
    exists_stdSimplex_kkt_of_isConstrainedSolution hp hq hf₀ hf hx₀_zero hsol
  obtain ⟨x_s, hx_s⟩ := hslater
  exact ⟨w, pos_weight_zero_of_slater hel hx_s, htr, hel⟩

/-- When `p + q = 1`, subtracting a real constant `c` preserves `(op, p, q)`-convexity. -/
theorem IsGenConvex.sub_const_of_add_eq_one {X : Type*} {op : X → X → X} {p q : ℝ}
    (hpq : p + q = 1) {f₀ : X → ℝ} (hf₀ : IsGenConvex op p q f₀) (c : ℝ) :
    IsGenConvex op p q (fun x ↦ f₀ x - c) := by
  refine isGenConvex_iff.2 fun x y ↦ ?_
  have hxy := hf₀.apply_le x y
  have hc : c = p * c + q * c := by
    rw [← add_mul, hpq, one_mul]
  linarith

/-- **Unshifted necessary KKT conditions when `p + q = 1`.**
When `0 < p`, `0 < q`, and `p + q = 1`, any constrained solution `x₀` (without requiring
`f₀ x₀ = 0`) admits `w : Convexity.StdSimplex ℝ (Fin (n + 1))` with
`∀ i, w.weights i.succ * f i x₀ = 0` and
`∀ x, 0 ≤ w.weights 0 * (f₀ x - f₀ x₀) + ∑ i, w.weights i.succ * f i x`. -/
theorem exists_stdSimplex_kkt_sub_of_add_eq_one {X : Type*} {op : X → X → X} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) {n : ℕ} {f₀ : X → ℝ} {f : Fin n → X → ℝ}
    (hf₀ : IsGenConvex op p q f₀) (hf : ∀ i, IsGenConvex op p q (f i))
    {x₀ : X} (hsol : IsConstrainedSolution f₀ f x₀) :
    ∃ w : Convexity.StdSimplex ℝ (Fin (n + 1)),
      (∀ i : Fin n, w.weights i.succ * f i x₀ = 0) ∧
      ∀ x : X, 0 ≤ w.weights 0 * (f₀ x - f₀ x₀) + ∑ i : Fin n, w.weights i.succ * f i x := by
  have hsol_shift : IsConstrainedSolution (fun x ↦ f₀ x - f₀ x₀) f x₀ := by
    rw [isConstrainedSolution_iff] at hsol ⊢
    exact ⟨hsol.1, fun x hx ↦ by linarith [hsol.2 x hx]⟩
  exact exists_stdSimplex_kkt_of_isConstrainedSolution hp hq
    (hf₀.sub_const_of_add_eq_one hpq (f₀ x₀)) hf (sub_self (f₀ x₀)) hsol_shift

end Necessity

/-! ### Sufficient KKT conditions and Equivalence under Slater Qualification -/

section Sufficiency

/-- **General Lagrangian saddle-point sufficiency for `IsMinOn`.**
If `0 < w.weights 0`, complementary slackness `∀ i, w.weights i.succ * f i x₀ = 0` holds, and `x₀`
minimizes the Lagrangian `x ↦ w.weights 0 * f₀ x + ∑ i, w.weights i.succ * f i x` on `X`, then
`IsMinOn f₀ (constrainedFeasibleSet f) x₀`. -/
theorem isMinOn_constrainedFeasibleSet_of_lagrangian_le {X : Type*} {n : ℕ}
    {f₀ : X → ℝ} {f : Fin n → X → ℝ} {x₀ : X}
    {w : Convexity.StdSimplex ℝ (Fin (n + 1))} (hw0 : 0 < w.weights 0)
    (htr : ∀ i : Fin n, w.weights i.succ * f i x₀ = 0)
    (hlag : ∀ x : X,
      w.weights 0 * f₀ x₀ + ∑ i : Fin n, w.weights i.succ * f i x₀ ≤
        w.weights 0 * f₀ x + ∑ i : Fin n, w.weights i.succ * f i x) :
    IsMinOn f₀ (constrainedFeasibleSet f) x₀ := by
  rw [isMinOn_iff]
  intro x hx
  have hx_feas := mem_constrainedFeasibleSet_iff.1 hx
  have hsum_x_nonpos : ∑ i : Fin n, w.weights i.succ * f i x ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (w.weights_nonneg i.succ) (hx_feas i)
  have hsum_x₀_zero : ∑ i : Fin n, w.weights i.succ * f i x₀ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ htr i
  have hineq := hlag x
  rw [hsum_x₀_zero, add_zero] at hineq
  have hmul : w.weights 0 * f₀ x₀ ≤ w.weights 0 * f₀ x := by linarith
  exact le_of_mul_le_mul_left hmul hw0

/-- **Sufficient KKT condition for `IsMinOn` when `f₀ x₀ ≤ 0`.**
If `f₀ x₀ ≤ 0`, `0 < w.weights 0`, `∀ i, w.weights i.succ * f i x₀ = 0`, and
`∀ x, 0 ≤ w.weights 0 * f₀ x + ∑ i, w.weights i.succ * f i x`, then `f₀ x₀ ≤ f₀ x` for every
admissible `x ∈ constrainedFeasibleSet f`. -/
theorem isMinOn_constrainedFeasibleSet_of_kkt_nonpos {X : Type*} {n : ℕ}
    {f₀ : X → ℝ} {f : Fin n → X → ℝ} {x₀ : X} (hx₀_nonpos : f₀ x₀ ≤ 0)
    {w : Convexity.StdSimplex ℝ (Fin (n + 1))} (hw0 : 0 < w.weights 0)
    (htr : ∀ i : Fin n, w.weights i.succ * f i x₀ = 0)
    (hel : ∀ x : X, 0 ≤ w.weights 0 * f₀ x + ∑ i : Fin n, w.weights i.succ * f i x) :
    IsMinOn f₀ (constrainedFeasibleSet f) x₀ := by
  refine isMinOn_constrainedFeasibleSet_of_lagrangian_le hw0 htr fun x ↦ ?_
  calc w.weights 0 * f₀ x₀ + ∑ i : Fin n, w.weights i.succ * f i x₀
      = w.weights 0 * f₀ x₀ := by simp [htr]
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw0.le hx₀_nonpos
    _ ≤ w.weights 0 * f₀ x + ∑ i : Fin n, w.weights i.succ * f i x := hel x

/-- **Sufficient KKT condition for `IsMinOn` under the normalization `f₀ x₀ = 0`.**
If `f₀ x₀ = 0`, `0 < w.weights 0`, `∀ i, w.weights i.succ * f i x₀ = 0`, and
`∀ x, 0 ≤ w.weights 0 * f₀ x + ∑ i, w.weights i.succ * f i x`, then `f₀ x₀ ≤ f₀ x` for every
admissible `x ∈ constrainedFeasibleSet f`. -/
theorem isMinOn_constrainedFeasibleSet_of_kkt {X : Type*} {n : ℕ}
    {f₀ : X → ℝ} {f : Fin n → X → ℝ} {x₀ : X} (hx₀_zero : f₀ x₀ = 0)
    {w : Convexity.StdSimplex ℝ (Fin (n + 1))} (hw0 : 0 < w.weights 0)
    (htr : ∀ i : Fin n, w.weights i.succ * f i x₀ = 0)
    (hel : ∀ x : X, 0 ≤ w.weights 0 * f₀ x + ∑ i : Fin n, w.weights i.succ * f i x) :
    IsMinOn f₀ (constrainedFeasibleSet f) x₀ :=
  isMinOn_constrainedFeasibleSet_of_kkt_nonpos hx₀_zero.le hw0 htr hel

/-- **Sufficient KKT condition for `IsConstrainedSolution` when `f₀ x₀ ≤ 0` and `x₀` is feasible.**
If `∀ i, f i x₀ ≤ 0`, `f₀ x₀ ≤ 0`, `0 < w.weights 0`, `∀ i, w.weights i.succ * f i x₀ = 0`, and
`∀ x, 0 ≤ w.weights 0 * f₀ x + ∑ i, w.weights i.succ * f i x`, then
`IsConstrainedSolution f₀ f x₀`. -/
theorem isConstrainedSolution_of_kkt_nonpos {X : Type*} {n : ℕ}
    {f₀ : X → ℝ} {f : Fin n → X → ℝ} {x₀ : X}
    (hx₀_feas : ∀ i : Fin n, f i x₀ ≤ 0) (hx₀_nonpos : f₀ x₀ ≤ 0)
    {w : Convexity.StdSimplex ℝ (Fin (n + 1))} (hw0 : 0 < w.weights 0)
    (htr : ∀ i : Fin n, w.weights i.succ * f i x₀ = 0)
    (hel : ∀ x : X, 0 ≤ w.weights 0 * f₀ x + ∑ i : Fin n, w.weights i.succ * f i x) :
    IsConstrainedSolution f₀ f x₀ :=
  ⟨hx₀_feas, isMinOn_constrainedFeasibleSet_of_kkt_nonpos hx₀_nonpos hw0 htr hel⟩

/-- **Sufficient KKT condition for `IsConstrainedSolution` under `f₀ x₀ = 0` and feasibility.**
If `∀ i, f i x₀ ≤ 0`, `f₀ x₀ = 0`, `0 < w.weights 0`, `∀ i, w.weights i.succ * f i x₀ = 0`, and
`∀ x, 0 ≤ w.weights 0 * f₀ x + ∑ i, w.weights i.succ * f i x`, then
`IsConstrainedSolution f₀ f x₀`. -/
theorem isConstrainedSolution_of_kkt {X : Type*} {n : ℕ}
    {f₀ : X → ℝ} {f : Fin n → X → ℝ} {x₀ : X}
    (hx₀_feas : ∀ i : Fin n, f i x₀ ≤ 0) (hx₀_zero : f₀ x₀ = 0)
    {w : Convexity.StdSimplex ℝ (Fin (n + 1))} (hw0 : 0 < w.weights 0)
    (htr : ∀ i : Fin n, w.weights i.succ * f i x₀ = 0)
    (hel : ∀ x : X, 0 ≤ w.weights 0 * f₀ x + ∑ i : Fin n, w.weights i.succ * f i x) :
    IsConstrainedSolution f₀ f x₀ :=
  isConstrainedSolution_of_kkt_nonpos hx₀_feas hx₀_zero.le hw0 htr hel

/-- **Sufficient KKT condition over an arbitrary finite constraint index `[Fintype ι]`.**
If `∀ i, f i x₀ ≤ 0`, `f₀ x₀ = 0`, `0 < w.weights none`, `∀ i, w.weights (some i) * f i x₀ = 0`,
and `∀ x, 0 ≤ w.weights none * f₀ x + ∑ i, w.weights (some i) * f i x`, then
`IsConstrainedSolution f₀ f x₀`. -/
theorem isConstrainedSolution_of_option_kkt {X ι : Type*} [Fintype ι]
    {f₀ : X → ℝ} {f : ι → X → ℝ} {x₀ : X}
    (hx₀_feas : ∀ i : ι, f i x₀ ≤ 0) (hx₀_zero : f₀ x₀ = 0)
    {w : Convexity.StdSimplex ℝ (Option ι)} (hw0 : 0 < w.weights none)
    (htr : ∀ i : ι, w.weights (some i) * f i x₀ = 0)
    (hel : ∀ x : X, 0 ≤ w.weights none * f₀ x + ∑ i : ι, w.weights (some i) * f i x) :
    IsConstrainedSolution f₀ f x₀ := by
  refine isConstrainedSolution_iff.2 ⟨hx₀_feas, fun x hx ↦ ?_⟩
  have hsum_x_nonpos : ∑ i : ι, w.weights (some i) * f i x ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (w.weights_nonneg (some i)) (hx i)
  have hsum_x₀_zero : ∑ i : ι, w.weights (some i) * f i x₀ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ htr i
  have hel_x := hel x
  have hmul : w.weights none * f₀ x₀ ≤ w.weights none * f₀ x := by
    calc w.weights none * f₀ x₀
        = w.weights none * f₀ x₀ + ∑ i : ι, w.weights (some i) * f i x₀ := by
          rw [hsum_x₀_zero, add_zero]
      _ = 0 := by rw [hx₀_zero, mul_zero, hsum_x₀_zero, add_zero]
      _ ≤ w.weights none * f₀ x + ∑ i : ι, w.weights (some i) * f i x := hel_x
      _ ≤ w.weights none * f₀ x := by linarith
  exact le_of_mul_le_mul_left hmul hw0

/-- **Necessary and sufficient KKT characterization under Slater strict feasibility.**
For `(op, p, q)`-convex functions `f₀` and `f : Fin n → X → ℝ` (`0 < p`, `0 < q`), a point `x₀ : X`
with `f₀ x₀ = 0` under Slater strict feasibility `∃ x_s, ∀ i, f i x_s < 0` solves `(MP)` if and
only if `x₀` is primal feasible and admits `w : Convexity.StdSimplex ℝ (Fin (n + 1))` with
`0 < w.weights 0`, complementary slackness `(TR)`, and Lagrangian nonnegativity `(EL)`. -/
theorem isConstrainedSolution_iff_exists_pos_stdSimplex_kkt_of_slater {X : Type*}
    {op : X → X → X} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {n : ℕ}
    {f₀ : X → ℝ} {f : Fin n → X → ℝ}
    (hf₀ : IsGenConvex op p q f₀) (hf : ∀ i, IsGenConvex op p q (f i))
    {x₀ : X} (hx₀_zero : f₀ x₀ = 0) (hslater : ∃ x_s : X, ∀ i : Fin n, f i x_s < 0) :
    IsConstrainedSolution f₀ f x₀ ↔
      (∀ i : Fin n, f i x₀ ≤ 0) ∧
      ∃ w : Convexity.StdSimplex ℝ (Fin (n + 1)),
        0 < w.weights 0 ∧
        (∀ i : Fin n, w.weights i.succ * f i x₀ = 0) ∧
        ∀ x : X, 0 ≤ w.weights 0 * f₀ x + ∑ i : Fin n, w.weights i.succ * f i x := by
  refine ⟨fun hsol ↦ ⟨mem_constrainedFeasibleSet_iff.1 hsol.feasible,
    exists_pos_stdSimplex_kkt_of_slater hp hq hf₀ hf hx₀_zero hsol hslater⟩, ?_⟩
  rintro ⟨hx₀_feas, w, hw0, htr, hel⟩
  exact isConstrainedSolution_of_kkt hx₀_feas hx₀_zero hw0 htr hel

end Sufficiency

/-! ### Counterexamples for Converse Hypotheses and Active-Multiplier Witness -/

section CounterexamplesAndWitnesses

/-- **Counterexample to the KKT converse without primal feasibility.**
On `ℝ` equipped with `(midpoint ℝ, 1 / 2, 1 / 2)`-convexity (`n = 1`), the convex functions
`f₀ x = x ^ 2` and `f 0 x = x + 1` at `x₀ = 0` with standard-simplex weight
`w = Convexity.StdSimplex.single 0` (`w.weights = ![1, 0]`) satisfy `f₀ 0 = 0`, nonempty feasible
set (`-1 ∈ constrainedFeasibleSet f`), `0 < w.weights 0`, complementary slackness `(TR)`, and
Lagrangian nonnegativity `(EL)`, yet `0 ∉ constrainedFeasibleSet f` and
`¬ IsConstrainedSolution f₀ f 0`. -/
theorem kkt_infeasible_counterexample_real :
    let op : ℝ → ℝ → ℝ := midpoint ℝ
    let f₀ : ℝ → ℝ := fun x ↦ x ^ 2
    let f : Fin 1 → ℝ → ℝ := fun _ x ↦ x + 1
    let x₀ : ℝ := 0
    let w : Convexity.StdSimplex ℝ (Fin 2) := Convexity.StdSimplex.single 0
    IsGenConvex op (1 / 2) (1 / 2) f₀ ∧
      (∀ i : Fin 1, IsGenConvex op (1 / 2) (1 / 2) (f i)) ∧
      (constrainedFeasibleSet f).Nonempty ∧
      f₀ x₀ = 0 ∧
      0 < w.weights 0 ∧
      (∀ i : Fin 1, w.weights i.succ * f i x₀ = 0) ∧
      (∀ x : ℝ, 0 ≤ w.weights 0 * f₀ x + ∑ i : Fin 1, w.weights i.succ * f i x) ∧
      x₀ ∉ constrainedFeasibleSet f ∧
      ¬ IsConstrainedSolution f₀ f x₀ := by
  dsimp only
  let op : ℝ → ℝ → ℝ := midpoint ℝ
  let f₀ : ℝ → ℝ := fun x ↦ x ^ 2
  let f : Fin 1 → ℝ → ℝ := fun _ x ↦ x + 1
  let w : Convexity.StdSimplex ℝ (Fin 2) := Convexity.StdSimplex.single 0
  have hf₀ : IsGenConvex op (1 / 2) (1 / 2) f₀ := isGenConvex_midpoint_sq
  have hf : ∀ i : Fin 1, IsGenConvex op (1 / 2) (1 / 2) (f i) := fun _ ↦
    isGenConvex_iff.2 fun x y ↦ by
      dsimp only [op, f]
      rw [midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]
      linarith
  have hfeas_ne : (constrainedFeasibleSet f).Nonempty :=
    ⟨-1, mem_constrainedFeasibleSet_iff.2 fun _ ↦ by dsimp only [f]; norm_num⟩
  have hw0 : 0 < w.weights 0 := by
    simp [w, Convexity.StdSimplex.single]
  have htr : ∀ i : Fin 1, w.weights i.succ * f i 0 = 0 := by
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [w, Convexity.StdSimplex.single]
  have hel : ∀ x : ℝ, 0 ≤ w.weights 0 * f₀ x + ∑ i : Fin 1, w.weights i.succ * f i x := by
    intro x
    rw [Fin.sum_univ_one]
    simp only [w, Convexity.StdSimplex.single, Finsupp.single_eq_same, one_mul, f₀]
    have hw1 : (Finsupp.single (0 : Fin 2) (1 : ℝ)) ((0 : Fin 1).succ) = 0 := by simp
    rw [hw1, zero_mul, add_zero]
    exact sq_nonneg x
  have hnot_feas : (0 : ℝ) ∉ constrainedFeasibleSet f := by
    rw [mem_constrainedFeasibleSet_iff]
    intro h
    have h0 := h 0
    dsimp only [f] at h0
    norm_num at h0
  exact ⟨hf₀, hf, hfeas_ne, by norm_num [f₀], hw0, htr, hel, hnot_feas,
    fun hsol ↦ hnot_feas hsol.feasible⟩

/-- **Disproof of the unamended KKT converse without primal feasibility.**
Even on `X = ℝ` with `(midpoint ℝ, 1 / 2, 1 / 2)`-convexity, nonempty feasible set, and
`f₀ x₀ = 0`, conditions `0 < w.weights 0`, `(TR)`, and `(EL)` do not universally imply
`IsConstrainedSolution f₀ f x₀`. -/
theorem not_forall_isConstrainedSolution_of_kkt_without_feasible :
    ¬ (∀ (op : ℝ → ℝ → ℝ) (p q : ℝ) (n : ℕ) (f₀ : ℝ → ℝ) (f : Fin n → ℝ → ℝ)
        (x₀ : ℝ) (w : Convexity.StdSimplex ℝ (Fin (n + 1))),
        0 < p → 0 < q →
        IsGenConvex op p q f₀ →
        (∀ i, IsGenConvex op p q (f i)) →
        (constrainedFeasibleSet f).Nonempty →
        f₀ x₀ = 0 →
        0 < w.weights 0 →
        (∀ i : Fin n, w.weights i.succ * f i x₀ = 0) →
        (∀ x : ℝ, 0 ≤ w.weights 0 * f₀ x + ∑ i : Fin n, w.weights i.succ * f i x) →
        IsConstrainedSolution f₀ f x₀) := by
  intro hall
  obtain ⟨hf₀, hf, hne, hx₀_zero, hw0, htr, hel, -, hnot_sol⟩ :=
    kkt_infeasible_counterexample_real
  exact hnot_sol (hall (midpoint ℝ) (1 / 2) (1 / 2) 1 (fun x ↦ x ^ 2) (fun _ x ↦ x + 1) 0
    (Convexity.StdSimplex.single 0) (by norm_num) (by norm_num) hf₀ hf hne hx₀_zero hw0 htr hel)

/-- **Counterexample to the KKT converse without `f₀ x₀ ≤ 0`.**
On `ℝ` with `(midpoint ℝ, 1 / 2, 1 / 2)`-convexity (`n = 1`), `f₀ x = x ^ 2 + 1`, `f 0 x = -1`,
`x₀ = 1`, and `w = Convexity.StdSimplex.single 0`, the point `x₀ = 1` is strictly feasible and
satisfies `0 < w.weights 0`, `(TR)`, and `(EL)`, yet `¬ IsMinOn f₀ (constrainedFeasibleSet f) 1`
and `¬ IsConstrainedSolution f₀ f 1`. -/
theorem kkt_nonzero_objective_counterexample_real :
    let op : ℝ → ℝ → ℝ := midpoint ℝ
    let f₀ : ℝ → ℝ := fun x ↦ x ^ 2 + 1
    let f : Fin 1 → ℝ → ℝ := fun _ _ ↦ -1
    let x₀ : ℝ := 1
    let w : Convexity.StdSimplex ℝ (Fin 2) := Convexity.StdSimplex.single 0
    IsGenConvex op (1 / 2) (1 / 2) f₀ ∧
      (∀ i : Fin 1, IsGenConvex op (1 / 2) (1 / 2) (f i)) ∧
      x₀ ∈ constrainedFeasibleSet f ∧
      0 < w.weights 0 ∧
      (∀ i : Fin 1, w.weights i.succ * f i x₀ = 0) ∧
      (∀ x : ℝ, 0 ≤ w.weights 0 * f₀ x + ∑ i : Fin 1, w.weights i.succ * f i x) ∧
      ¬ IsMinOn f₀ (constrainedFeasibleSet f) x₀ ∧
      ¬ IsConstrainedSolution f₀ f x₀ := by
  dsimp only
  let op : ℝ → ℝ → ℝ := midpoint ℝ
  let f₀ : ℝ → ℝ := fun x ↦ x ^ 2 + 1
  let f : Fin 1 → ℝ → ℝ := fun _ _ ↦ -1
  let w : Convexity.StdSimplex ℝ (Fin 2) := Convexity.StdSimplex.single 0
  have hf₀ : IsGenConvex op (1 / 2) (1 / 2) f₀ :=
    isGenConvex_iff.2 fun x y ↦ by
      dsimp only [op, f₀]
      rw [midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]
      nlinarith [sq_nonneg (x - y)]
  have hf : ∀ i : Fin 1, IsGenConvex op (1 / 2) (1 / 2) (f i) := fun _ ↦
    isGenConvex_iff.2 fun _ _ ↦ by dsimp only [f]; norm_num
  have hfeas : (1 : ℝ) ∈ constrainedFeasibleSet f :=
    mem_constrainedFeasibleSet_iff.2 fun _ ↦ by dsimp only [f]; norm_num
  have hw0 : 0 < w.weights 0 := by simp [w, Convexity.StdSimplex.single]
  have htr : ∀ i : Fin 1, w.weights i.succ * f i 1 = 0 := by
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [w, Convexity.StdSimplex.single]
  have hel : ∀ x : ℝ, 0 ≤ w.weights 0 * f₀ x + ∑ i : Fin 1, w.weights i.succ * f i x := by
    intro x
    rw [Fin.sum_univ_one]
    simp only [w, Convexity.StdSimplex.single, Finsupp.single_eq_same, one_mul, f₀]
    have hw1 : (Finsupp.single (0 : Fin 2) (1 : ℝ)) ((0 : Fin 1).succ) = 0 := by simp
    rw [hw1, zero_mul, add_zero]
    positivity
  have hnot_min : ¬ IsMinOn f₀ (constrainedFeasibleSet f) 1 := by
    rw [isMinOn_iff]
    intro hmin
    have h0_feas : (0 : ℝ) ∈ constrainedFeasibleSet f :=
      mem_constrainedFeasibleSet_iff.2 fun _ ↦ by dsimp only [f]; norm_num
    have hle := hmin 0 h0_feas
    dsimp only [f₀] at hle
    norm_num at hle
  exact ⟨hf₀, hf, hfeas, hw0, htr, hel, hnot_min, fun hsol ↦ hnot_min hsol.isMinOn⟩

/-- **Concrete active-constraint KKT witness on `ℝ` with unique positive multipliers.**
For `f₀ x = (x + 1) ^ 2 - 1` and `f 0 x = -x` under `(midpoint ℝ, 1 / 2, 1 / 2)`-convexity at
`x₀ = 0`, `f₀ 0 = 0`, `f₀ (-1) = -1 < 0` (so `0` is not an unconstrained minimizer), `0` solves
`(MP)` with Slater point `x_s = 1`, and `exists_pos_stdSimplex_kkt_of_slater` produces a simplex
multiplier `w` uniquely forced to satisfy `w.weights 0 = 1 / 3` and `w.weights 1 = 2 / 3`. -/
theorem kkt_active_constraint_witness_real :
    let op : ℝ → ℝ → ℝ := midpoint ℝ
    let f₀ : ℝ → ℝ := fun x ↦ (x + 1) ^ 2 - 1
    let f : Fin 1 → ℝ → ℝ := fun _ x ↦ -x
    IsGenConvex op (1 / 2) (1 / 2) f₀ ∧
      (∀ i : Fin 1, IsGenConvex op (1 / 2) (1 / 2) (f i)) ∧
      f₀ 0 = 0 ∧
      f₀ (-1) < 0 ∧
      IsConstrainedSolution f₀ f 0 ∧
      (∃ w : Convexity.StdSimplex ℝ (Fin 2),
        0 < w.weights 0 ∧
        0 < w.weights 1 ∧
        (∀ i : Fin 1, w.weights i.succ * f i 0 = 0) ∧
        (∀ x : ℝ, 0 ≤ w.weights 0 * f₀ x + ∑ i : Fin 1, w.weights i.succ * f i x) ∧
        w.weights 0 = 1 / 3 ∧
        w.weights 1 = 2 / 3) ∧
      ∀ w : Convexity.StdSimplex ℝ (Fin 2),
        (∀ x : ℝ, 0 ≤ w.weights 0 * f₀ x + ∑ i : Fin 1, w.weights i.succ * f i x) →
        w.weights 0 = 1 / 3 ∧ w.weights 1 = 2 / 3 := by
  dsimp only
  let op : ℝ → ℝ → ℝ := midpoint ℝ
  let f₀ : ℝ → ℝ := fun x ↦ (x + 1) ^ 2 - 1
  let f : Fin 1 → ℝ → ℝ := fun _ x ↦ -x
  have hf₀ : IsGenConvex op (1 / 2) (1 / 2) f₀ :=
    isGenConvex_iff.2 fun x y ↦ by
      dsimp only [op, f₀]
      rw [midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]
      nlinarith [sq_nonneg (x - y)]
  have hf : ∀ i : Fin 1, IsGenConvex op (1 / 2) (1 / 2) (f i) := fun _ ↦
    isGenConvex_iff.2 fun x y ↦ by
      dsimp only [op, f]
      rw [midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]
      linarith
  have hx₀_zero : f₀ 0 = 0 := by norm_num [f₀]
  have hunconstr : f₀ (-1) < 0 := by norm_num [f₀]
  have hsol : IsConstrainedSolution f₀ f 0 := by
    refine isConstrainedSolution_iff.2 ⟨fun _ ↦ by norm_num [f], fun x hx ↦ ?_⟩
    have hx_nonneg : 0 ≤ x := by
      have h0 := hx 0
      dsimp only [f] at h0
      linarith
    dsimp only [f₀]
    nlinarith [sq_nonneg x]
  have hslater : ∃ x_s : ℝ, ∀ i : Fin 1, f i x_s < 0 :=
    ⟨1, fun _ ↦ by dsimp only [f]; norm_num⟩
  have huniq : ∀ w : Convexity.StdSimplex ℝ (Fin 2),
      (∀ x : ℝ, 0 ≤ w.weights 0 * f₀ x + ∑ i : Fin 1, w.weights i.succ * f i x) →
      w.weights 0 = 1 / 3 ∧ w.weights 1 = 2 / 3 := by
    intro w hel
    have hx_s : ∀ i : Fin 1, f i 1 < 0 := fun _ ↦ by dsimp only [f]; norm_num
    have hw0_pos : 0 < w.weights 0 := pos_weight_zero_of_slater hel hx_s
    have htot : w.weights 0 + w.weights 1 = 1 := w.total_fin_two
    let a : ℝ := w.weights 0
    let b : ℝ := w.weights 1
    let x_star : ℝ := -(2 * a - b) / (2 * a)
    have hx_star := hel x_star
    rw [Fin.sum_univ_one] at hx_star
    have hsucc : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    rw [hsucc] at hx_star
    change 0 ≤ a * ((x_star + 1) ^ 2 - 1) + b * (-x_star) at hx_star
    have hquad : a * ((x_star + 1) ^ 2 - 1) + b * (-x_star) =
        -(2 * a - b) ^ 2 / (4 * a) := by
      dsimp only [x_star]
      have ha_ne : a ≠ 0 := hw0_pos.ne'
      field_simp [ha_ne]
      ring
    rw [hquad] at hx_star
    have hdenom_pos : 0 < 4 * a := by positivity
    have hsq_nonpos : (2 * a - b) ^ 2 ≤ 0 := by
      have hmul := mul_nonneg hx_star hdenom_pos.le
      have hsimp : -(2 * a - b) ^ 2 / (4 * a) * (4 * a) = -(2 * a - b) ^ 2 :=
        div_mul_cancel₀ _ hdenom_pos.ne'
      linarith
    have h2ab : 2 * a - b = 0 := sq_eq_zero_iff.1 (le_antisymm hsq_nonpos (sq_nonneg _))
    dsimp only [a, b] at h2ab
    exact ⟨by linarith, by linarith⟩
  obtain ⟨w, hw0, htr, hel⟩ :=
    exists_pos_stdSimplex_kkt_of_slater (by norm_num) (by norm_num) hf₀ hf hx₀_zero hsol hslater
  obtain ⟨hw0_val, hw1_val⟩ := huniq w hel
  exact ⟨hf₀, hf, hx₀_zero, hunconstr, hsol,
    ⟨w, hw0, by rw [hw1_val]; norm_num, htr, hel, hw0_val, hw1_val⟩, huniq⟩

end CounterexamplesAndWitnesses

end Papers.«arxiv_2112_10181»
